/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G035.Coordinates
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
def q11EdgeS001G035082P04U : Rat := ((8266872944339791492579 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082P04LogArgument : Rat := ((68781800322890020679723382023581064612071241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082P04AtanArgument : Rat := ((8266872944339791492579 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082P04U_exact : q11EdgeS001G035082X - pinnedEdge 4 = q11EdgeS001G035082P04U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 32 - (24 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (8266872944339791492579 : Int) * 5016804105376814605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G035082X - pinnedEdge 4) = N3.frac (8266872944339791492579) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082P04U = N3.frac (8266872944339791492579) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8266872944339791492579 : Int) * 5016804105376814605000 = (8266872944339791492579 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X - pinnedEdge 4) = q11EdgeS001G035082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082P04LogArgument_exact : q11EdgeS001G035082P04U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082P04LogArgument := by
  have hBridge1 : q11EdgeS001G035082P04U = N3.frac (8266872944339791492579) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8266872944339791492579 : Int) * (8266872944339791492579 : Int) * (25168323431725661139517896296541306025000000 : Int) = (68341188277857253329320882023581064612071241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082P04U * q11EdgeS001G035082P04U) = N3.frac (68341188277857253329320882023581064612071241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04U ^ 2) = (q11EdgeS001G035082P04U * q11EdgeS001G035082P04U) := pow_two q11EdgeS001G035082P04U
  have hBridge8 : (q11EdgeS001G035082P04U ^ 2) = N3.frac (68341188277857253329320882023581064612071241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt10 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132757228810000000 : Int) * (132757228810000000 : Int) * (1006732937269026445580715851861652241 : Int) = (17624481801310694016100000000000000 : Int) * 1003360821075362921 * 1003360821075362921 := rfl
  have hBridge14 : (q11EdgeS001G035082Y * q11EdgeS001G035082Y) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G035082Y ^ 2) = (q11EdgeS001G035082Y * q11EdgeS001G035082Y) := pow_two q11EdgeS001G035082Y
  have hBridge16 : (q11EdgeS001G035082Y ^ 2) = N3.frac (17624481801310694016100000000000000) (1006732937269026445580715851861652241) := hBridge15.trans hBridge14
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006732937269026445580715851861652241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((68341188277857253329320882023581064612071241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082P04U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082P04LogArgument = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 = (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082P04U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082P04AtanArgument_exact : q11EdgeS001G035082P04U / q11EdgeS001G035082Y = q11EdgeS001G035082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G035082P04U = N3.frac (8266872944339791492579) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8266872944339791492579 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (8266872944339791492579 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082P04U / q11EdgeS001G035082Y) = N3.frac (8266872944339791492579) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082P04AtanArgument = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8266872944339791492579 : Int) * 663786144050000000000 = (8266872944339791492579 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082P04U / q11EdgeS001G035082Y) = q11EdgeS001G035082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082P04LogK : Int := 2
def q11EdgeS001G035082P04LogDown : Rat := ((751206069005 : Rat) / 1099511627776)
def q11EdgeS001G035082P04LogUp : Rat := ((375603034503 : Rat) / 549755813888)
def q11EdgeS001G035082P04LogY : Rat := ((-348305558771 : Rat) / 1850717696781)
theorem q11EdgeS001G035082P04LogK_exact : logRed q11EdgeS001G035082P04LogArgument = q11EdgeS001G035082P04LogK := by
  have hBridge1 : q11EdgeS001G035082P04LogArgument = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (980865472930844515758088413338771052802361 : Int) * 68781800322890020679723382023581064612071241 + (-2680579550154035118879968415083879213585265 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082P04LogArgument.num = (68781800322890020679723382023581064612071241 : Int) ∧ q11EdgeS001G035082P04LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (980865472930844515758088413338771052802361) (-2680579550154035118879968415083879213585265) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68781800322890020679723382023581064612071241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68781800322890020679723382023581064612071241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68781800322890020679723382023581064612071241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50336646863451322279035792593082612050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68781800322890020679723382023581064612071241 : Int) * 1 * (50336646863451322279035792593082612050000000 : Int) = (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082P04LogArgument / pow2z (1 : Int)) = N3.frac (68781800322890020679723382023581064612071241) (50336646863451322279035792593082612050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50336646863451322279035792593082612050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50336646863451322279035792593082612049999999 rfl
  have hInt41 : (4 : Int) * 50336646863451322279035792593082612050000000 < (68781800322890020679723382023581064612071241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4998813514864772923026975698412745636213722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G035082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68781800322890020679723382023581064612071241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G035082P04LogDown_exact : rdn (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK) = q11EdgeS001G035082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogArgument = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68781800322890020679723382023581064612071241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK) = N3.frac (68781800322890020679723382023581064612071241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751206069005 : Int) * 100673293726902644558071585186165224100000000 ≤ (68781800322890020679723382023581064612071241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12347397381246775067344061713591150286390016 rfl
  have hInt18 : (68781800322890020679723382023581064612071241 : Int) * 1099511627776 < ((751206069005 : Int)+1) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88325896345655869490727523472574073813609983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK)) = N3.frac (751206069005) 1099511627776 := root129_rdn_cert (751206069005 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P04LogDown = N3.frac (751206069005) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751206069005 : Int) * 1099511627776 = (751206069005 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK)) = q11EdgeS001G035082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P04LogUp_exact : rup (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK) = q11EdgeS001G035082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G035082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G035082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogArgument = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100673293726902644558071585186165224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68781800322890020679723382023581064612071241 : Int) * 1 * (100673293726902644558071585186165224100000000 : Int) = (68781800322890020679723382023581064612071241 : Int) * 25168323431725661139517896296541306025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK) = N3.frac (68781800322890020679723382023581064612071241) (100673293726902644558071585186165224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100673293726902644558071585186165224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751206069006 : Int)-1) * 100673293726902644558071585186165224100000000 < (68781800322890020679723382023581064612071241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12347397381246775067344061713591150286390015 rfl
  have hInt18 : (68781800322890020679723382023581064612071241 : Int) * 1099511627776 ≤ (751206069006 : Int) * 100673293726902644558071585186165224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 88325896345655869490727523472574073813609984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK)) = N3.frac (751206069006) 1099511627776 := root129_rup_cert (751206069006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082P04LogUp = N3.frac (375603034503) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751206069006 : Int) * 549755813888 = (375603034503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082P04LogArgument / pow2z q11EdgeS001G035082P04LogK)) = q11EdgeS001G035082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082P04LogY_exact : logCoordinate q11EdgeS001G035082P04LogDown = q11EdgeS001G035082P04LogY := by
  have hBridge1 : q11EdgeS001G035082P04LogDown = N3.frac (751206069005) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751206069005 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-348305558771 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082P04LogDown - (1 : Rat)) = N3.frac (-348305558771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((751206069005 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1850717696781 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082P04LogDown + (1 : Rat)) = N3.frac (1850717696781) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-348305558771 : Int) * 1099511627776 * (1850717696781 : Int) = (-348305558771 : Int) * 1099511627776 * (1850717696781 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082P04LogDown - (1 : Rat)) / (q11EdgeS001G035082P04LogDown + (1 : Rat))) = N3.frac (-348305558771) (1850717696781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082P04LogDown = ((q11EdgeS001G035082P04LogDown - (1 : Rat)) / (q11EdgeS001G035082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082P04LogDown = N3.frac (-348305558771) (1850717696781) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt23 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-348305558771 : Int) * 1850717696781 = (-348305558771 : Int) * 1850717696781 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082P04LogDown = q11EdgeS001G035082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082P04LogH0 : Rat := ((61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444 : Rat) / 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795)
def q11EdgeS001G035082P04LogH1 : Rat := ((6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489 : Rat) / 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595)
def q11EdgeS001G035082P04LogH2 : Rat := ((1058193186669127074604491241428841212682119110556755855359397293935129330464 : Rat) / 5156803006158439311870558373285192636506839852344034724316355975293893157395)
def q11EdgeS001G035082P04LogH3 : Rat := ((44235577895738739443464700437588889819261253890317 : Rat) / 301113468491879697075855711140088944390260756515039)
def q11EdgeS001G035082P04LogH4 : Rat := ((1435872843903669290765020 : Rat) / 12558905308320688011793857)
def q11EdgeS001G035082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P04LogP1 : Rat := ((121316762270778535030441 : Rat) / 3425155993178369457761961)
def q11EdgeS001G035082P04LogP2 : Rat := ((14717756807864594251314362137315763768796654481 : Rat) / 11731693577605702483474897836626841989230938565521)
def q11EdgeS001G035082P04LogP3 : Rat := ((1785510603818841336381147203323078749593418601610576500152304294056121 : Rat) / 40182880567468358274316039272352150414339011836447023825841734872419946681)
def q11EdgeS001G035082P04LogP4 : Rat := ((216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361 : Rat) / 137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441)
def q11EdgeS001G035082P04LogP5 : Rat := ((26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201 : Rat) / 471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801)
def q11EdgeS001G035082P04LogP6 : Rat := ((3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641 : Rat) / 1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761)
theorem q11EdgeS001G035082P04LogH6_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 6 0 = q11EdgeS001G035082P04LogH6 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082P04LogH5_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 5 1 = q11EdgeS001G035082P04LogH5 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3425155993178369457761961 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH6)) = q11EdgeS001G035082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 5 0 q11EdgeS001G035082P04LogH6 q11EdgeS001G035082P04LogH5 q11EdgeS001G035082P04LogH6_exact hBridge32
theorem q11EdgeS001G035082P04LogH4_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 4 2 = q11EdgeS001G035082P04LogH4 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH4 = N3.frac (1435872843903669290765020) (12558905308320688011793857) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37676715924962064035381571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (1 : Int) * (37676715924962064035381571 : Int) = (121316762270778535030441 : Int) * 3425155993178369457761961 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH5) = N3.frac (121316762270778535030441) (37676715924962064035381571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37676715924962064035381571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12558905308320688011793857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37676715924962064035381571 + (121316762270778535030441 : Int) * 9) * (12558905308320688011793857 : Int) = (1435872843903669290765020 : Int) * 9 * 37676715924962064035381571 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH5)) = N3.frac (1435872843903669290765020) (12558905308320688011793857) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12558905308320688011793857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12558905308320688011793857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1435872843903669290765020 : Int) * 12558905308320688011793857 = (1435872843903669290765020 : Int) * 12558905308320688011793857 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH5)) = q11EdgeS001G035082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 4 1 q11EdgeS001G035082P04LogH5 q11EdgeS001G035082P04LogH4 q11EdgeS001G035082P04LogH5_exact hBridge32
theorem q11EdgeS001G035082P04LogH3_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 3 3 = q11EdgeS001G035082P04LogH3 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH3 = N3.frac (44235577895738739443464700437588889819261253890317) (301113468491879697075855711140088944390260756515039) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH4 = N3.frac (1435872843903669290765020) (12558905308320688011793857) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12558905308320688011793857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43016209784554242439407958734298420627180108073577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (1435872843903669290765020 : Int) * (43016209784554242439407958734298420627180108073577 : Int) = (174195444454928143436677386184352741725877973820 : Int) * 3425155993178369457761961 * 12558905308320688011793857 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH4) = N3.frac (174195444454928143436677386184352741725877973820) (43016209784554242439407958734298420627180108073577) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43016209784554242439407958734298420627180108073577 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301113468491879697075855711140088944390260756515039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43016209784554242439407958734298420627180108073577 + (174195444454928143436677386184352741725877973820 : Int) * 7) * (301113468491879697075855711140088944390260756515039 : Int) = (44235577895738739443464700437588889819261253890317 : Int) * 7 * 43016209784554242439407958734298420627180108073577 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH4)) = N3.frac (44235577895738739443464700437588889819261253890317) (301113468491879697075855711140088944390260756515039) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301113468491879697075855711140088944390260756515039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301113468491879697075855711140088944390260756515039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44235577895738739443464700437588889819261253890317 : Int) * 301113468491879697075855711140088944390260756515039 = (44235577895738739443464700437588889819261253890317 : Int) * 301113468491879697075855711140088944390260756515039 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH4)) = q11EdgeS001G035082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 3 2 q11EdgeS001G035082P04LogH4 q11EdgeS001G035082P04LogH3 q11EdgeS001G035082P04LogH4_exact hBridge32
theorem q11EdgeS001G035082P04LogH2_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 2 4 = q11EdgeS001G035082P04LogH2 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH2 = N3.frac (1058193186669127074604491241428841212682119110556755855359397293935129330464) (5156803006158439311870558373285192636506839852344034724316355975293893157395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH3 = N3.frac (44235577895738739443464700437588889819261253890317) (301113468491879697075855711140088944390260756515039) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301113468491879697075855711140088944390260756515039 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1031360601231687862374111674657038527301367970468806944863271195058778631479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (44235577895738739443464700437588889819261253890317 : Int) * (1031360601231687862374111674657038527301367970468806944863271195058778631479 : Int) = (5366517087487842446075913354360537076150228017589782099225219775270139797 : Int) * 3425155993178369457761961 * 301113468491879697075855711140088944390260756515039 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH3) = N3.frac (5366517087487842446075913354360537076150228017589782099225219775270139797) (1031360601231687862374111674657038527301367970468806944863271195058778631479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1031360601231687862374111674657038527301367970468806944863271195058778631479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5156803006158439311870558373285192636506839852344034724316355975293893157395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1031360601231687862374111674657038527301367970468806944863271195058778631479 + (5366517087487842446075913354360537076150228017589782099225219775270139797 : Int) * 5) * (5156803006158439311870558373285192636506839852344034724316355975293893157395 : Int) = (1058193186669127074604491241428841212682119110556755855359397293935129330464 : Int) * 5 * 1031360601231687862374111674657038527301367970468806944863271195058778631479 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH3)) = N3.frac (1058193186669127074604491241428841212682119110556755855359397293935129330464) (5156803006158439311870558373285192636506839852344034724316355975293893157395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5156803006158439311870558373285192636506839852344034724316355975293893157395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5156803006158439311870558373285192636506839852344034724316355975293893157395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1058193186669127074604491241428841212682119110556755855359397293935129330464 : Int) * 5156803006158439311870558373285192636506839852344034724316355975293893157395 = (1058193186669127074604491241428841212682119110556755855359397293935129330464 : Int) * 5156803006158439311870558373285192636506839852344034724316355975293893157395 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH3)) = q11EdgeS001G035082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 2 3 q11EdgeS001G035082P04LogH3 q11EdgeS001G035082P04LogH2 q11EdgeS001G035082P04LogH3_exact hBridge32
theorem q11EdgeS001G035082P04LogH1_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 1 5 = q11EdgeS001G035082P04LogH1 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH1 = N3.frac (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489) (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH2 = N3.frac (1058193186669127074604491241428841212682119110556755855359397293935129330464) (5156803006158439311870558373285192636506839852344034724316355975293893157395) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5156803006158439311870558373285192636506839852344034724316355975293893157395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (1058193186669127074604491241428841212682119110556755855359397293935129330464 : Int) * (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) = (128376571263696062923009525853142009387216273989088626404060198683119831150834555731252062188654624 : Int) * 3425155993178369457761961 * 5156803006158439311870558373285192636506839852344034724316355975293893157395 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH2) = N3.frac (128376571263696062923009525853142009387216273989088626404060198683119831150834555731252062188654624) (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 + (128376571263696062923009525853142009387216273989088626404060198683119831150834555731252062188654624 : Int) * 3) * (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) = (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489 : Int) * 3 * 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH2)) = N3.frac (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489) (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489 : Int) * 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 = (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489 : Int) * 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH2)) = q11EdgeS001G035082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 1 4 q11EdgeS001G035082P04LogH2 q11EdgeS001G035082P04LogH1 q11EdgeS001G035082P04LogH2_exact hBridge32
theorem q11EdgeS001G035082P04LogH0_exact : hsum (q11EdgeS001G035082P04LogY ^ 2) 0 6 = q11EdgeS001G035082P04LogH0 := by
  have hBridge1 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt2 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge6 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge8 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082P04LogH0 = N3.frac (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444) (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082P04LogH1 = N3.frac (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489) (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595) := rfl
  have hInt19 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (121316762270778535030441 : Int) * (6015994811991632887114332960491610137698135857698517860252801314815321243970790746206742665060938489 : Int) * (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) = (729841012428625934899250082059192823332690458219451562985280448457526253164070362730447297729577017239128681243653643543649 : Int) * 3425155993178369457761961 * 17662854722183810472573970303915404384932758751128287701546223348396604238459868571426471808616851595 := rfl
  have hBridge23 : ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH1) = N3.frac (729841012428625934899250082059192823332690458219451562985280448457526253164070362730447297729577017239128681243653643543649) (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 + (729841012428625934899250082059192823332690458219451562985280448457526253164070362730447297729577017239128681243653643543649 : Int) * 1) * (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) = (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444 : Int) * 1 * 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH1)) = N3.frac (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444) (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444 : Int) * 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 = (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444 : Int) * 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082P04LogY ^ 2) * q11EdgeS001G035082P04LogH1)) = q11EdgeS001G035082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 0 5 q11EdgeS001G035082P04LogH1 q11EdgeS001G035082P04LogH0 q11EdgeS001G035082P04LogH1_exact hBridge32
theorem q11EdgeS001G035082P04LogP0_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P04LogP0 := by
  have hBridge1 : q11EdgeS001G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082P04LogP1_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P04LogP1 := by
  have hBridge1 : q11EdgeS001G035082P04LogP1 = N3.frac (121316762270778535030441) (3425155993178369457761961) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (121316762270778535030441 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP0 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121316762270778535030441 : Int) * 3425155993178369457761961 = (121316762270778535030441 : Int) * 3425155993178369457761961 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP0 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 0 q11EdgeS001G035082P04LogP0 q11EdgeS001G035082P04LogP1 q11EdgeS001G035082P04LogP0_exact hBridge19
theorem q11EdgeS001G035082P04LogP2_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P04LogP2 := by
  have hBridge1 : q11EdgeS001G035082P04LogP2 = N3.frac (14717756807864594251314362137315763768796654481) (11731693577605702483474897836626841989230938565521) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP1 = N3.frac (121316762270778535030441) (3425155993178369457761961) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11731693577605702483474897836626841989230938565521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121316762270778535030441 : Int) * (121316762270778535030441 : Int) * (11731693577605702483474897836626841989230938565521 : Int) = (14717756807864594251314362137315763768796654481 : Int) * 3425155993178369457761961 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP1 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (14717756807864594251314362137315763768796654481) (11731693577605702483474897836626841989230938565521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11731693577605702483474897836626841989230938565521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11731693577605702483474897836626841989230938565521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14717756807864594251314362137315763768796654481 : Int) * 11731693577605702483474897836626841989230938565521 = (14717756807864594251314362137315763768796654481 : Int) * 11731693577605702483474897836626841989230938565521 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP1 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 1 q11EdgeS001G035082P04LogP1 q11EdgeS001G035082P04LogP2 q11EdgeS001G035082P04LogP1_exact hBridge19
theorem q11EdgeS001G035082P04LogP3_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P04LogP3 := by
  have hBridge1 : q11EdgeS001G035082P04LogP3 = N3.frac (1785510603818841336381147203323078749593418601610576500152304294056121) (40182880567468358274316039272352150414339011836447023825841734872419946681) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP2 = N3.frac (14717756807864594251314362137315763768796654481) (11731693577605702483474897836626841989230938565521) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (11731693577605702483474897836626841989230938565521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40182880567468358274316039272352150414339011836447023825841734872419946681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14717756807864594251314362137315763768796654481 : Int) * (121316762270778535030441 : Int) * (40182880567468358274316039272352150414339011836447023825841734872419946681 : Int) = (1785510603818841336381147203323078749593418601610576500152304294056121 : Int) * 11731693577605702483474897836626841989230938565521 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP2 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (1785510603818841336381147203323078749593418601610576500152304294056121) (40182880567468358274316039272352150414339011836447023825841734872419946681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40182880567468358274316039272352150414339011836447023825841734872419946681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40182880567468358274316039272352150414339011836447023825841734872419946681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1785510603818841336381147203323078749593418601610576500152304294056121 : Int) * 40182880567468358274316039272352150414339011836447023825841734872419946681 = (1785510603818841336381147203323078749593418601610576500152304294056121 : Int) * 40182880567468358274316039272352150414339011836447023825841734872419946681 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP2 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 2 q11EdgeS001G035082P04LogP2 q11EdgeS001G035082P04LogP3 q11EdgeS001G035082P04LogP2_exact hBridge19
theorem q11EdgeS001G035082P04LogP4_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P04LogP4 := by
  have hBridge1 : q11EdgeS001G035082P04LogP4 = N3.frac (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361) (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP3 = N3.frac (1785510603818841336381147203323078749593418601610576500152304294056121) (40182880567468358274316039272352150414339011836447023825841734872419946681) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (40182880567468358274316039272352150414339011836447023825841734872419946681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1785510603818841336381147203323078749593418601610576500152304294056121 : Int) * (121316762270778535030441 : Int) * (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 : Int) = (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361 : Int) * 40182880567468358274316039272352150414339011836447023825841734872419946681 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP3 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361) (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361 : Int) * 137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 = (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361 : Int) * 137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP3 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 3 q11EdgeS001G035082P04LogP3 q11EdgeS001G035082P04LogP4 q11EdgeS001G035082P04LogP3_exact hBridge19
theorem q11EdgeS001G035082P04LogP5_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P04LogP5 := by
  have hBridge1 : q11EdgeS001G035082P04LogP5 = N3.frac (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201) (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP4 = N3.frac (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361) (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (216612365455444611104897567306090144227631258778858700754003864661880238860063947178097379361 : Int) * (121316762270778535030441 : Int) * (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 : Int) = (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201 : Int) * 137632634198834886799277690679860293908566951307493150921139402714778734325661313543582897210001441 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP4 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201) (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201 : Int) * 471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 = (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201 : Int) * 471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP4 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 4 q11EdgeS001G035082P04LogP4 q11EdgeS001G035082P04LogP5 q11EdgeS001G035082P04LogP4_exact hBridge19
theorem q11EdgeS001G035082P04LogP6_exact : (q11EdgeS001G035082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P04LogP6 := by
  have hBridge1 : q11EdgeS001G035082P04LogP6 = N3.frac (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641) (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761) := rfl
  have hBridge2 : q11EdgeS001G035082P04LogP5 = N3.frac (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201) (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801) := rfl
  have hBridge3 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hInt4 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge8 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge10 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge9.trans hBridge8
  have hInt11 : (471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26278710844869174477099211792710003184660387923296600483781278506925334977424362252736293359103948168759278460128201 : Int) * (121316762270778535030441 : Int) * (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 : Int) = (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641 : Int) * 471413241883065524470419078681145788942914557241047875843722671743196325397055370920826015919330262518602652941417444985801 * 3425155993178369457761961 := rfl
  have hBridge15 : (q11EdgeS001G035082P04LogP5 * (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641) (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641 : Int) * 1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 = (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641 : Int) * 1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 := rfl
  have hBridge19 : (q11EdgeS001G035082P04LogP5 * (q11EdgeS001G035082P04LogY ^ 2)) = q11EdgeS001G035082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04LogY ^ 2) 5 q11EdgeS001G035082P04LogP5 q11EdgeS001G035082P04LogP6 q11EdgeS001G035082P04LogP5_exact hBridge19
def q11EdgeS001G035082P04LogPositive : QI := ⟨((69087330851 : Rat) / 68719476736), ((1105397295313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P04LogPositive_exact : logPos q11EdgeS001G035082P04LogArgument q11EdgeS001G035082P04LogK = q11EdgeS001G035082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082P04LogArgument q11EdgeS001G035082P04LogK q11EdgeS001G035082P04LogDown q11EdgeS001G035082P04LogUp q11EdgeS001G035082P04LogY q11EdgeS001G035082P04LogH0 q11EdgeS001G035082P04LogP6 q11EdgeS001G035082P04LogPositive
    q11EdgeS001G035082P04LogDown_exact q11EdgeS001G035082P04LogUp_exact q11EdgeS001G035082P04LogY_exact q11EdgeS001G035082P04LogH0_exact q11EdgeS001G035082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04LogDown = N3.frac (751206069005) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082P04LogUp = N3.frac (375603034503) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G035082P04LogY = N3.frac (-348305558771) (1850717696781) := rfl
  have hBridge7 : q11EdgeS001G035082P04LogH0 = N3.frac (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444) (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795) := rfl
  have hBridge8 : q11EdgeS001G035082P04LogP6 = N3.frac (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641) (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (751206069005 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 751206069004 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1850717696781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850717696780 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-348305558771 : Int) * 1 < (0 : Int) * 1850717696781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 348305558770 rfl
  have hBridge16 : q11EdgeS001G035082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082P04LogY) = N3.frac (348305558771) (1850717696781) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-348305558771) (1850717696781))
  have hInt18 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-348305558771 : Int) * (61227873720755368241936365179472902404340058637487262296263023322167721345786176297569786007376960707126469142058892416721444 : Int) * (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) = (-21326008768667925355705513588861016971196813499228905821494932883413432934323878241612560284666329427127396116289111500595537136277985324 : Int) * 1850717696781 * 60498032708326742307037115097413709581007368179267810733277742873710195092622105934839338709647383689887340460815238773177795 := rfl
  have hBridge22 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0) = N3.frac (-21326008768667925355705513588861016971196813499228905821494932883413432934323878241612560284666329427127396116289111500595537136277985324) (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-21326008768667925355705513588861016971196813499228905821494932883413432934323878241612560284666329427127396116289111500595537136277985324 : Int) * (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) = (-42652017537335850711411027177722033942393626998457811642989865766826865868647756483225120569332658854254792232578223001191074272555970648 : Int) * 1 * 111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) = N3.frac (-42652017537335850711411027177722033942393626998457811642989865766826865868647756483225120569332658854254792232578223001191074272555970648) (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2988287036870690403802821875132054657557448176063252684224850349372086470645085771936159437310930928863551388667611337489664812282522857445679200391367563865341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (348305558771 : Int) * (3188048116349523386236957095840770950514801780887807457646170942932033885085482187017533756361602481693646724236152925500933374570297566641 : Int) * (2988287036870690403802821875132054657557448176063252684224850349372086470645085771936159437310930928863551388667611337489664812282522857445679200391367563865341 : Int) = (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 1850717696781 * 1614663890699426210688034618859936388822338172743665477607259887226374961252484250951890848142354487145062957353014453370721173565733074878882915761 := rfl
  have hBridge32 : ((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) = N3.frac (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211) (2988287036870690403802821875132054657557448176063252684224850349372086470645085771936159437310930928863551388667611337489664812282522857445679200391367563865341) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1850717696781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-348305558771 : Int) * (-348305558771 : Int) * (3425155993178369457761961 : Int) = (121316762270778535030441 : Int) * 1850717696781 * 1850717696781 := rfl
  have hBridge37 : (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) = N3.frac (121316762270778535030441) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082P04LogY ^ 2) = (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogY) := pow_two q11EdgeS001G035082P04LogY
  have hBridge39 : (q11EdgeS001G035082P04LogY ^ 2) = N3.frac (121316762270778535030441) (3425155993178369457761961) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3425155993178369457761961 - (121316762270778535030441 : Int) * 1) * (3425155993178369457761961 : Int) = (3303839230907590922731520 : Int) * 1 * 3425155993178369457761961 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2)) = N3.frac (3303839230907590922731520) (3425155993178369457761961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2988287036870690403802821875132054657557448176063252684224850349372086470645085771936159437310930928863551388667611337489664812282522857445679200391367563865341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3425155993178369457761961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2882443884392113182729459381810337320751171035602077705349754488408103899898962593555719861107865820847673562587793535135978468243837823792083737231626464133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3303839230907590922731520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 3425155993178369457761961 * (2882443884392113182729459381810337320751171035602077705349754488408103899898962593555719861107865820847673562587793535135978468243837823792083737231626464133120 : Int) = (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 2988287036870690403802821875132054657557448176063252684224850349372086470645085771936159437310930928863551388667611337489664812282522857445679200391367563865341 * (3303839230907590922731520 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))) = N3.frac (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211) (2882443884392113182729459381810337320751171035602077705349754488408103899898962593555719861107865820847673562587793535135978468243837823792083737231626464133120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2882443884392113182729459381810337320751171035602077705349754488408103899898962593555719861107865820847673562587793535135978468243837823792083737231626464133120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * (1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 : Int) = (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 1 * 2882443884392113182729459381810337320751171035602077705349754488408103899898962593555719861107865820847673562587793535135978468243837823792083737231626464133120 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2)))) = N3.frac (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211) (1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G035082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G035082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375603034503 : Int) * 1099511627776 - (751206069005 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751206069005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (751206069005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (751206069005 : Int) = (1 : Int) * 1099511627776 * (751206069005 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) / q11EdgeS001G035082P04LogDown) = N3.frac (1) (751206069005) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-42652017537335850711411027177722033942393626998457811642989865766826865868647756483225120569332658854254792232578223001191074272555970648 : Int) * 1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 - (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895) * (3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432 : Int) = (-1207846363733273513380312865614350286129622176197733213877024480266197335474674923078263819563892946878122716293177719642688938946611347199751171035712118637421 : Int) * 111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 * 1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) = N3.frac (-1207846363733273513380312865614350286129622176197733213877024480266197335474674923078263819563892946878122716293177719642688938946611347199751171035712118637421) (3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1207846363733273513380312865614350286129622176197733213877024480266197335474674923078263819563892946878122716293177719642688938946611347199751171035712118637421 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432) * (1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000 : Int) = (1519995169525984251823384571385923671816994405149261567555207650092814852618364211629385689934831893632718664057062319813899425884203088149696507337772367403533538498558124719 : Int) * 3170688272831324501002405319991371052826288139162285475884729937248914289888858852911291847218652402932440918846572888649576315068221606171292110954789110546432 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogK : Rat) * L2.lo)) = N3.frac (1519995169525984251823384571385923671816994405149261567555207650092814852618364211629385689934831893632718664057062319813899425884203088149696507337772367403533538498558124719) (1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-42652017537335850711411027177722033942393626998457811642989865766826865868647756483225120569332658854254792232578223001191074272555970648 : Int) * 1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 + (1110414880553954763782795392277573125962482824398433684996510486686526015420204876249109216983882528315285920725746992876008934111750135968635114558211 : Int) * 111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895) * (15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160 : Int) = (-6039231794237240194714559524850252800541502109814043932619581331407755970269802276146811820339061960745197958529598342247010851460860185540252863868588072906463 : Int) * 111964779753736072082868639981368303045655188978524992195264015002003268417895752861731651801991742447210883899009569883882176842612177895 * 1441221942196056591364729690905168660375585517801038852674877244204051949949481296777859930553932910423836781293896767567989234121918911896041868615813232066560 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) = N3.frac (-6039231794237240194714559524850252800541502109814043932619581331407755970269802276146811820339061960745197958529598342247010851460860185540252863868588072906463) (15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751206069005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6039231794237240194714559524850252800541502109814043932619581331407755970269802276146811820339061960745197958529598342247010851460860185540252863868588072906463 : Int) * 751206069005 + (1 : Int) * 15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160) * (2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880 : Int) = (-862747399173733744292105768602281256344063626042165479469453686310264425970634695019527415686698331239577442621525231111851907063129522353103515869948207920233 : Int) * 15853441364156622505012026599956855264131440695811427379423649686244571449444294264556459236093262014662204594232864443247881575341108030856460554773945552732160 * 751206069005 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) / q11EdgeS001G035082P04LogDown)) = N3.frac (-862747399173733744292105768602281256344063626042165479469453686310264425970634695019527415686698331239577442621525231111851907063129522353103515869948207920233) (2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-862747399173733744292105768602281256344063626042165479469453686310264425970634695019527415686698331239577442621525231111851907063129522353103515869948207920233 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880) * (215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000 : Int) = (217142167408248574192702481867105741258913541598065817672660059896033052980277439735440712288482228431986406331884933132057187195357693018369520133178238637549029183472071143 : Int) * 2264777337736660357858860942850979323447348670830203911346235669463510207063470609222351319441894573523172084890409206178268796477301147265208650681992221818880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) / q11EdgeS001G035082P04LogDown)) + ((q11EdgeS001G035082P04LogK : Rat) * L2.hi)) = N3.frac (217142167408248574192702481867105741258913541598065817672660059896033052980277439735440712288482228431986406331884933132057187195357693018369520133178238637549029183472071143) (215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105397293616 : Int) * 1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000 ≤ (1519995169525984251823384571385923671816994405149261567555207650092814852618364211629385689934831893632718664057062319813899425884203088149696507337772367403533538498558124719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1115265193573874609877477872222684048400781534970536206445343681761830150111702831982541914702158548354175375363916947392045653358452811544971815285249712758806738737712594944 rfl
  have hInt115 : (1519995169525984251823384571385923671816994405149261567555207650092814852618364211629385689934831893632718664057062319813899425884203088149696507337772367403533538498558124719 : Int) * 1099511627776 < ((1105397293616 : Int)+1) * 1511901985564863443852617893214879537976402349072592485372891396164376397079877306419034885033918572870464763091360515904224545988188555799146705129046016000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 396636791990988833975140020992195489575620814102056278927547714402546246968174474436492970331760024516289387727443568512178892629735744254174889843796303241193261262287405055 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogK : Rat) * L2.lo))) = N3.frac (1105397293616) 1099511627776 := root129_rdn_cert (1105397293616 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105397295313 : Int)-1) * 215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000 < (217142167408248574192702481867105741258913541598065817672660059896033052980277439735440712288482228431986406331884933132057187195357693018369520133178238637549029183472071143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103153886234326322413203322502062113863146253998023090300793650696880168117157789354487103721994695419533513380144264964139749956130241502828894827955696527905097874006867967 rfl
  have hInt119 : (217142167408248574192702481867105741258913541598065817672660059896033052980277439735440712288482228431986406331884933132057187195357693018369520133178238637549029183472071143 : Int) * 1099511627776 ≤ (1105397295313 : Int) * 215985997937837634836088270459268505425200335581798926481841628023482342439982472345576412147702653267209251870194359414889220855455507971306672161292288000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112832111703511312422884947957206391562054081583775836181047977326602174322824682991089308425707957847675738490050094450749470899325266468477777333336591472094902125993132032 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) / q11EdgeS001G035082P04LogDown)) + ((q11EdgeS001G035082P04LogK : Rat) * L2.hi))) = N3.frac (1105397295313) 1099511627776 := root129_rup_cert (1105397295313 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082P04LogPositive.lo = N3.frac (69087330851) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G035082P04LogPositive.hi = N3.frac (1105397295313) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105397293616 : Int) * 68719476736 = (69087330851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogK : Rat) * L2.lo))) = q11EdgeS001G035082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105397295313 : Int) * 1099511627776 = (1105397295313 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082P04LogY * q11EdgeS001G035082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082P04LogY) * q11EdgeS001G035082P04LogP6) / ((1 : Rat) - (q11EdgeS001G035082P04LogY ^ 2))))) + ((q11EdgeS001G035082P04LogUp - q11EdgeS001G035082P04LogDown) / q11EdgeS001G035082P04LogDown)) + ((q11EdgeS001G035082P04LogK : Rat) * L2.hi))) = q11EdgeS001G035082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082P04LogValue : QI := ⟨((69087330851 : Rat) / 68719476736), ((1105397295313 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G035082P04LogValue_exact : logI q11EdgeS001G035082P04LogArgument = q11EdgeS001G035082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082P04LogArgument q11EdgeS001G035082P04LogK q11EdgeS001G035082P04LogPositive q11EdgeS001G035082P04LogValue q11EdgeS001G035082P04LogK_exact q11EdgeS001G035082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04LogArgument = N3.frac (68781800322890020679723382023581064612071241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (68781800322890020679723382023581064612071241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68781800322890020679723382023581064612071240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P04LogPositive.lo = N3.frac (69087330851) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G035082P04LogPositive.hi = N3.frac (1105397295313) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G035082P04LogValue.lo = N3.frac (69087330851) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G035082P04LogValue.hi = N3.frac (1105397295313) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (69087330851 : Int) * 68719476736 = (69087330851 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G035082P04LogPositive.lo = q11EdgeS001G035082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1105397295313 : Int) * 1099511627776 = (1105397295313 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G035082P04LogPositive.hi = q11EdgeS001G035082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082P04AtanMagnitude : Rat := ((8266872944339791492579 : Rat) / 663786144050000000000)
def q11EdgeS001G035082P04AtanReduced : Rat := ((663786144050000000000 : Rat) / 8266872944339791492579)
def q11EdgeS001G035082P04AtanRatio : Rat := ((663786144050000000000 : Rat) / 8266872944339791492579)
def q11EdgeS001G035082P04AtanDown : Rat := ((44142482209 : Rat) / 549755813888)
def q11EdgeS001G035082P04AtanUp : Rat := ((88284964419 : Rat) / 1099511627776)
def q11EdgeS001G035082P04AtanIndex : Nat := 0
theorem q11EdgeS001G035082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082P04AtanArgument = q11EdgeS001G035082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082P04AtanArgument = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (8266872944339791492579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8266872944339791492579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082P04AtanMagnitude = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8266872944339791492579 : Int) * 663786144050000000000 = (8266872944339791492579 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082P04AtanArgument = q11EdgeS001G035082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082P04AtanMagnitude = q11EdgeS001G035082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G035082P04AtanMagnitude = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (8266872944339791492579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7603086800289791492578 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (8266872944339791492579 : Int) = (663786144050000000000 : Int) * 1 * (8266872944339791492579 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082P04AtanMagnitude) = N3.frac (663786144050000000000) (8266872944339791492579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082P04AtanReduced = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hInt14 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 8266872944339791492579 = (663786144050000000000 : Int) * 8266872944339791492579 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082P04AtanMagnitude) = q11EdgeS001G035082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082P04AtanIndex_exact : atIdx q11EdgeS001G035082P04AtanReduced = q11EdgeS001G035082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G035082P04AtanReduced = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8266872944339791492579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8266872944339791492578 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 8266872944339791492579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2956583791939791492578 rfl
  have hBridge13 : q11EdgeS001G035082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082P04AtanIndex]
theorem q11EdgeS001G035082P04AtanRatio_exact : (q11EdgeS001G035082P04AtanReduced - (q11EdgeS001G035082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082P04AtanReduced * ((q11EdgeS001G035082P04AtanIndex : Rat) / 4)) = q11EdgeS001G035082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G035082P04AtanReduced = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 8266872944339791492579) * (8266872944339791492579 : Int) = (663786144050000000000 : Int) * 8266872944339791492579 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082P04AtanReduced - ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (8266872944339791492579) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8266872944339791492579 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082P04AtanReduced * ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082P04AtanReduced * ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (8266872944339791492579 : Int) = (663786144050000000000 : Int) * 8266872944339791492579 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P04AtanReduced - ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P04AtanReduced * ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (8266872944339791492579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082P04AtanRatio = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hInt35 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8266872944339791492579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 8266872944339791492579 = (663786144050000000000 : Int) * 8266872944339791492579 := rfl
  have hBridge38 : ((q11EdgeS001G035082P04AtanReduced - ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082P04AtanReduced * ((q11EdgeS001G035082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082P04AtanDown_exact : rdn q11EdgeS001G035082P04AtanRatio = q11EdgeS001G035082P04AtanDown := by
  have hBridge1 : q11EdgeS001G035082P04AtanRatio = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hInt2 : 0 < (8266872944339791492579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (88284964418 : Int) * 8266872944339791492579 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 404530708923873945978 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((88284964418 : Int)+1) * 8266872944339791492579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7862342235415917546600 rfl
  have hBridge5 : (rdn q11EdgeS001G035082P04AtanRatio) = N3.frac (88284964418) 1099511627776 := root129_rdn_cert (88284964418 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88284964418 : Int) * 549755813888 = (44142482209 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082P04AtanRatio) = q11EdgeS001G035082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082P04AtanUp_exact : rup q11EdgeS001G035082P04AtanRatio = q11EdgeS001G035082P04AtanUp := by
  have hBridge1 : q11EdgeS001G035082P04AtanRatio = N3.frac (663786144050000000000) (8266872944339791492579) := rfl
  have hInt2 : 0 < (8266872944339791492579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((88284964419 : Int)-1) * 8266872944339791492579 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404530708923873945977 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (88284964419 : Int) * 8266872944339791492579 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7862342235415917546601 rfl
  have hBridge5 : (rup q11EdgeS001G035082P04AtanRatio) = N3.frac (88284964419) 1099511627776 := root129_rup_cert (88284964419 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082P04AtanUp = N3.frac (88284964419) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (88284964419 : Int) * 1099511627776 = (88284964419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082P04AtanRatio) = q11EdgeS001G035082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082P04AtanH0 : Rat := ((1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G035082P04AtanH1 : Rat := ((1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G035082P04AtanH2 : Rat := ((2720567979729877150579312691015439845279394430424433776121312606959142931 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G035082P04AtanH3 : Rat := ((8997934072392639851054595323259118480602901330879 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G035082P04AtanH4 : Rat := ((3307008975320083296764855 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G035082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082P04AtanP1 : Rat := ((1948558735571881519681 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G035082P04AtanP2 : Rat := ((3796881145973489686446022399622649990341761 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G035082P04AtanP3 : Rat := ((7398445924914819566764264128813906820402071389257341253237698241 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G035082P04AtanP4 : Rat := ((14416306436648960296585411188366564734240304990129244783400903152681873066581580581121 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G035082P04AtanP5 : Rat := ((28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G035082P04AtanP6 : Rat := ((54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G035082P04AtanH6_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 6 0 = q11EdgeS001G035082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082P04AtanH5_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 5 1 = q11EdgeS001G035082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1948558735571881519681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH6)) = q11EdgeS001G035082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 5 0 q11EdgeS001G035082P04AtanH6 q11EdgeS001G035082P04AtanH5 q11EdgeS001G035082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_28bb280139ab7680 : q11EdgeS001G035082P04AtanH4 = N3.frac (3307008975320083296764855) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanH4_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 4 2 = q11EdgeS001G035082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH4 = N3.frac (3307008975320083296764855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28bb280139ab7680
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1948558735571881519681 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1948558735571881519681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH5) = N3.frac (-1948558735571881519681) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1948558735571881519681 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3307008975320083296764855 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH5)) = N3.frac (3307008975320083296764855) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3307008975320083296764855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3307008975320083296764855 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH5)) = q11EdgeS001G035082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 4 1 q11EdgeS001G035082P04AtanH5 q11EdgeS001G035082P04AtanH4 q11EdgeS001G035082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d3c79314f8dff106 : q11EdgeS001G035082P04AtanH3 = N3.frac (8997934072392639851054595323259118480602901330879) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanH3_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 3 3 = q11EdgeS001G035082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH3 = N3.frac (8997934072392639851054595323259118480602901330879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3c79314f8dff106
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH4 = N3.frac (3307008975320083296764855) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_28bb280139ab7680
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1948558735571881519681 : Int) * (3307008975320083296764855 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-6443901227474565047243511310411814788311611255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH4) = N3.frac (-6443901227474565047243511310411814788311611255) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-6443901227474565047243511310411814788311611255 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8997934072392639851054595323259118480602901330879 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH4)) = N3.frac (8997934072392639851054595323259118480602901330879) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8997934072392639851054595323259118480602901330879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8997934072392639851054595323259118480602901330879 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH4)) = q11EdgeS001G035082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 3 2 q11EdgeS001G035082P04AtanH4 q11EdgeS001G035082P04AtanH3 q11EdgeS001G035082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61186415d57cf434 : q11EdgeS001G035082P04AtanH2 = N3.frac (2720567979729877150579312691015439845279394430424433776121312606959142931) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanH2_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 2 4 = q11EdgeS001G035082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH2 = N3.frac (2720567979729877150579312691015439845279394430424433776121312606959142931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61186415d57cf434
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH3 = N3.frac (8997934072392639851054595323259118480602901330879) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d3c79314f8dff106
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1948558735571881519681 : Int) * (8997934072392639851054595323259118480602901330879 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-2504714719837221848970126089252446778248944511007859944609397133075657 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH3) = N3.frac (-2504714719837221848970126089252446778248944511007859944609397133075657) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-2504714719837221848970126089252446778248944511007859944609397133075657 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2720567979729877150579312691015439845279394430424433776121312606959142931 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH3)) = N3.frac (2720567979729877150579312691015439845279394430424433776121312606959142931) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2720567979729877150579312691015439845279394430424433776121312606959142931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2720567979729877150579312691015439845279394430424433776121312606959142931 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH3)) = q11EdgeS001G035082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 2 3 q11EdgeS001G035082P04AtanH3 q11EdgeS001G035082P04AtanH2 q11EdgeS001G035082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7bad8f9528b07ca9 : q11EdgeS001G035082P04AtanH1 = N3.frac (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanH1_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 1 5 = q11EdgeS001G035082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH1 = N3.frac (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7bad8f9528b07ca9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH2 = N3.frac (2720567979729877150579312691015439845279394430424433776121312606959142931) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_61186415d57cf434
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1948558735571881519681 : Int) * (2720567979729877150579312691015439845279394430424433776121312606959142931 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-5301186502619797612881620203127226741644611866666899792796750709678061329793810800657568525011 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH2) = N3.frac (-5301186502619797612881620203127226741644611866666899792796750709678061329793810800657568525011) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-5301186502619797612881620203127226741644611866666899792796750709678061329793810800657568525011 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH2)) = N3.frac (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH2)) = q11EdgeS001G035082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 1 4 q11EdgeS001G035082P04AtanH2 q11EdgeS001G035082P04AtanH1 q11EdgeS001G035082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1059a36dd18ea453 : q11EdgeS001G035082P04AtanH0 = N3.frac (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanH0_exact : hsum (-q11EdgeS001G035082P04AtanDown ^ 2) 0 6 = q11EdgeS001G035082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge8 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (-1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082P04AtanH0 = N3.frac (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1059a36dd18ea453
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082P04AtanH1 = N3.frac (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7bad8f9528b07ca9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-1948558735571881519681 : Int) * (1371409207743279278930784713851466909623379787308519455837132410581986996302259668706329714070829 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-2672271391791880058333824801129086386281313871568960841722305759193431644294026346785841701096817692827986897391485549 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH1) = N3.frac (-2672271391791880058333824801129086386281313871568960841722305759193431644294026346785841701096817692827986897391485549) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-2672271391791880058333824801129086386281313871568960841722305759193431644294026346785841701096817692827986897391485549 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH1)) = N3.frac (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082P04AtanDown ^ 2)) * q11EdgeS001G035082P04AtanH1)) = q11EdgeS001G035082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082P04AtanDown ^ 2) 0 5 q11EdgeS001G035082P04AtanH1 q11EdgeS001G035082P04AtanH0 q11EdgeS001G035082P04AtanH1_exact hBridge33
theorem q11EdgeS001G035082P04AtanP0_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f31bde5ecb5ca4e6 : q11EdgeS001G035082P04AtanP1 = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP1_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP1 = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f31bde5ecb5ca4e6
  have hBridge2 : q11EdgeS001G035082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP0 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1948558735571881519681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1948558735571881519681 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP0 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 0 q11EdgeS001G035082P04AtanP0 q11EdgeS001G035082P04AtanP1 q11EdgeS001G035082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_435546b98f99bf57 : q11EdgeS001G035082P04AtanP2 = N3.frac (3796881145973489686446022399622649990341761) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP2_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP2 = N3.frac (3796881145973489686446022399622649990341761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_435546b98f99bf57
  have hBridge2 : q11EdgeS001G035082P04AtanP1 = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f31bde5ecb5ca4e6
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1948558735571881519681 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3796881145973489686446022399622649990341761 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP1 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (3796881145973489686446022399622649990341761) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3796881145973489686446022399622649990341761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3796881145973489686446022399622649990341761 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP1 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 1 q11EdgeS001G035082P04AtanP1 q11EdgeS001G035082P04AtanP2 q11EdgeS001G035082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_98e8bc27a2501f20 : q11EdgeS001G035082P04AtanP3 = N3.frac (7398445924914819566764264128813906820402071389257341253237698241) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP3_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP3 = N3.frac (7398445924914819566764264128813906820402071389257341253237698241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98e8bc27a2501f20
  have hBridge2 : q11EdgeS001G035082P04AtanP2 = N3.frac (3796881145973489686446022399622649990341761) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_435546b98f99bf57
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3796881145973489686446022399622649990341761 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7398445924914819566764264128813906820402071389257341253237698241 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP2 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (7398445924914819566764264128813906820402071389257341253237698241) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7398445924914819566764264128813906820402071389257341253237698241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7398445924914819566764264128813906820402071389257341253237698241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP2 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 2 q11EdgeS001G035082P04AtanP2 q11EdgeS001G035082P04AtanP3 q11EdgeS001G035082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3435e5043f0aa6ed : q11EdgeS001G035082P04AtanP4 = N3.frac (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP4_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP4 = N3.frac (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3435e5043f0aa6ed
  have hBridge2 : q11EdgeS001G035082P04AtanP3 = N3.frac (7398445924914819566764264128813906820402071389257341253237698241) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_98e8bc27a2501f20
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7398445924914819566764264128813906820402071389257341253237698241 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP3 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP3 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 3 q11EdgeS001G035082P04AtanP3 q11EdgeS001G035082P04AtanP4 q11EdgeS001G035082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_818e58e2222fee2c : q11EdgeS001G035082P04AtanP5 = N3.frac (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP5_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP5 = N3.frac (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_818e58e2222fee2c
  have hBridge2 : q11EdgeS001G035082P04AtanP4 = N3.frac (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_3435e5043f0aa6ed
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14416306436648960296585411188366564734240304990129244783400903152681873066581580581121 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP4 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP4 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 4 q11EdgeS001G035082P04AtanP4 q11EdgeS001G035082P04AtanP5 q11EdgeS001G035082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_57dfd8797c7c9d61 : q11EdgeS001G035082P04AtanP6 = N3.frac (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanP6_exact : (q11EdgeS001G035082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G035082P04AtanP6 = N3.frac (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57dfd8797c7c9d61
  have hBridge2 : q11EdgeS001G035082P04AtanP5 = N3.frac (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_818e58e2222fee2c
  have hBridge3 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44142482209 : Int) * (44142482209 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1948558735571881519681 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082P04AtanDown ^ 2) = (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanDown) := pow_two q11EdgeS001G035082P04AtanDown
  have hBridge10 : (q11EdgeS001G035082P04AtanDown ^ 2) = N3.frac (1948558735571881519681) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28091019841813474947757483012198297520464231065887236214445053056379452618472388971507918640429436578542401 : Int) * (1948558735571881519681 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082P04AtanP5 * (q11EdgeS001G035082P04AtanDown ^ 2)) = N3.frac (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082P04AtanP5 * (q11EdgeS001G035082P04AtanDown ^ 2)) = q11EdgeS001G035082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082P04AtanDown ^ 2) 5 q11EdgeS001G035082P04AtanP5 q11EdgeS001G035082P04AtanP6 q11EdgeS001G035082P04AtanP5_exact hBridge19
def q11EdgeS001G035082P04AtanSeries : QI := ⟨((216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Rat) / (6435 * 2 ^ 507)), ((216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G035082P04AtanShifted : QI := ⟨((216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Rat) / (6435 * 2 ^ 507)), ((216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Rat) / (6435 * 2 ^ 507))⟩
def q11EdgeS001G035082P04AtanPositive : QI := ⟨((76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Rat) / (122737884521484375 * 2 ^ 507)), ((76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Rat) / (122737884521484375 * 2 ^ 507))⟩
def q11EdgeS001G035082P04AtanValue : QI := ⟨((409753215657 : Rat) / 274877906944), ((819506431315 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ddfa4c20957ffb74 : q11EdgeS001G035082P04AtanSeries.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a2e6c44db33274bf : q11EdgeS001G035082P04AtanSeries.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanSeries_exact : atser q11EdgeS001G035082P04AtanRatio = q11EdgeS001G035082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082P04AtanRatio q11EdgeS001G035082P04AtanDown q11EdgeS001G035082P04AtanUp q11EdgeS001G035082P04AtanH0 q11EdgeS001G035082P04AtanP6 q11EdgeS001G035082P04AtanSeries
    q11EdgeS001G035082P04AtanDown_exact q11EdgeS001G035082P04AtanUp_exact q11EdgeS001G035082P04AtanH0_exact q11EdgeS001G035082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04AtanDown = N3.frac (44142482209) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082P04AtanUp = N3.frac (88284964419) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082P04AtanH0 = N3.frac (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1059a36dd18ea453
  have hBridge7 : q11EdgeS001G035082P04AtanP6 = N3.frac (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_57dfd8797c7c9d61
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (44142482209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44142482209 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (44142482209 : Int) * (1245583284909985221386666165571420598958644826216776389598879629287311034076737605822818113253657309807925987835528445331 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (54983137993966800801513837523558682108388103168023948555199796682147642671181782505795003370542514902379174125218564816137096616179 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) = N3.frac (54983137993966800801513837523558682108388103168023948555199796682147642671181782505795003370542514902379174125218564816137096616179) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44142482209 : Int) * (54737002103888699966681926465100075653684922545016993309227964395444484420197951021984345486242595918461402633406172399774494081 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) = N3.frac (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat)) = N3.frac (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((54983137993966800801513837523558682108388103168023948555199796682147642671181782505795003370542514902379174125218564816137096616179 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) - ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat))) = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((54983137993966800801513837523558682108388103168023948555199796682147642671181782505795003370542514902379174125218564816137096616179 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2416227141544902507995395831747526348947340738734955628755267453851193594165765733246197338502973244588658480398317714227832440582518304929 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (216029239284108056481179688950019654444704822468879366653497076299303533129275087504603621778654708979159691428561581616130717852745593082833691821622609743 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) + ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat))) = N3.frac (216029239284108056481179688950019654444704822468879366653497076299303533129275087504603621778654708979159691428561581616130717852745593082833691821622609743) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((88284964419 : Int) * 549755813888 - (44142482209 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G035082P04AtanUp - q11EdgeS001G035082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((216029239284108056481179688950019654444704822468879366653497076299303533129275087504603621778654708979159691428561581616130717852745593082833691821622609743 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 507 : Nat) : Int)) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) + ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P04AtanUp - q11EdgeS001G035082P04AtanDown)) = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082P04AtanSeries.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddfa4c20957ffb74
  have hBridge52 : q11EdgeS001G035082P04AtanSeries.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2e6c44db33274bf
  have hInt53 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) - ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat))) = q11EdgeS001G035082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanH0) + ((q11EdgeS001G035082P04AtanDown * q11EdgeS001G035082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G035082P04AtanUp - q11EdgeS001G035082P04AtanDown)) = q11EdgeS001G035082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c05012121ee4ce55 : q11EdgeS001G035082P04AtanShifted.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_038c1cb0acd56941 : q11EdgeS001G035082P04AtanShifted.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanShifted_exact : atanS q11EdgeS001G035082P04AtanReduced = q11EdgeS001G035082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082P04AtanReduced q11EdgeS001G035082P04AtanRatio q11EdgeS001G035082P04AtanIndex q11EdgeS001G035082P04AtanSeries q11EdgeS001G035082P04AtanShifted
    q11EdgeS001G035082P04AtanIndex_exact q11EdgeS001G035082P04AtanRatio_exact q11EdgeS001G035082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04AtanSeries.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddfa4c20957ffb74
  have hBridge5 : q11EdgeS001G035082P04AtanSeries.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a2e6c44db33274bf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082P04AtanSeries.lo) = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) + (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * 1) * (((6435 * 2 ^ 507 : Nat) : Int) : Int) = (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * 1 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082P04AtanSeries.hi) = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082P04AtanShifted.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c05012121ee4ce55
  have hBridge17 : q11EdgeS001G035082P04AtanShifted.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038c1cb0acd56941
  have hInt18 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082P04AtanSeries.lo) = q11EdgeS001G035082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) = (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082P04AtanSeries.hi) = q11EdgeS001G035082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ff019a1936aa1bf6 : q11EdgeS001G035082P04AtanPositive.lo = N3.frac (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f14d13b9d370a40 : q11EdgeS001G035082P04AtanPositive.hi = N3.frac (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082P04AtanPositive_exact : atanP q11EdgeS001G035082P04AtanMagnitude = q11EdgeS001G035082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082P04AtanMagnitude q11EdgeS001G035082P04AtanReduced q11EdgeS001G035082P04AtanShifted q11EdgeS001G035082P04AtanPositive
    q11EdgeS001G035082P04AtanReduced_exact q11EdgeS001G035082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04AtanMagnitude = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (8266872944339791492579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7603086800289791492578 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082P04AtanShifted.lo = N3.frac (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c05012121ee4ce55
  have hBridge24 : q11EdgeS001G035082P04AtanShifted.hi = N3.frac (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423) (((6435 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_038c1cb0acd56941
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (216029239286560260084851980210876658616301383159491211019714006152303859671656589840944587570338567594053926149559321643201793489749036408455789003744921423 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Int) * 100000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P04AtanShifted.hi) = N3.frac (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 507 : Nat) : Int) - (216029239284105664416309559496536739002831392417793908786165728693231065414495774822945397670578795243794573485049438844235123518208507528717515128500730033 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) = (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Int) * 200000000000000000000 * ((6435 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P04AtanShifted.lo) = N3.frac (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082P04AtanPositive.lo = N3.frac (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff019a1936aa1bf6
  have hBridge46 : q11EdgeS001G035082P04AtanPositive.hi = N3.frac (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f14d13b9d370a40
  have hInt47 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082P04AtanShifted.hi) = q11EdgeS001G035082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) = (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082P04AtanShifted.lo) = q11EdgeS001G035082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082P04AtanValue_exact : atanI q11EdgeS001G035082P04AtanArgument = q11EdgeS001G035082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082P04AtanArgument q11EdgeS001G035082P04AtanMagnitude q11EdgeS001G035082P04AtanPositive q11EdgeS001G035082P04AtanValue
    q11EdgeS001G035082P04AtanMagnitude_exact q11EdgeS001G035082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04AtanArgument = N3.frac (8266872944339791492579) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (8266872944339791492579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8266872944339791492579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082P04AtanPositive.lo = N3.frac (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff019a1936aa1bf6
  have hBridge10 : q11EdgeS001G035082P04AtanPositive.hi = N3.frac (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371) (((122737884521484375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7f14d13b9d370a40
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1639012862628 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) ≤ (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36480082305365878387901908220040785643454571205236581293829100702792425951782020394044693102524979852190903057252646243538604437944177665345287843736295106028751896444928 rfl
  have hInt13 : (76660027469699081011558085801782808071015396989322192374524697808060844801915909866475796018500970668096729971287146185037560711888487208943782002875226371063942765527853 : Int) * 1099511627776 < ((1639012862628 : Int)+1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14946354613119651234985971904679918810925535157769087456964307387292097924839270525569181516901761483907621875268957899391847334206145831476413999617304893971248103555071 rfl
  have hBridge14 : (rdn q11EdgeS001G035082P04AtanPositive.lo) = N3.frac (1639012862628) 1099511627776 := root129_rdn_cert (1639012862628 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1639012862630 : Int)-1) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) < (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 36530247824350922459026969569412863937762370839157707642631868813142660544528510906089946372624754347916019833101512030516532535203491462464980878372543887170034410192895 rfl
  have hInt17 : (76660027469745898708740236692016789972011267792947529719305377435698642201172974727551508362229470729839333506228721931188090224130832490090453950823734934921037114588371 : Int) * 1099511627776 ≤ (1639012862630 : Int) * ((122737884521484375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14896189094134607163860910555307840516617735523847961108161539276941863332092780013523928246801986988182505099420092112413919236946832034356720964981056112829965589807104 rfl
  have hBridge18 : (rup q11EdgeS001G035082P04AtanPositive.hi) = N3.frac (1639012862630) 1099511627776 := root129_rup_cert (1639012862630 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082P04AtanValue.lo = N3.frac (409753215657) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G035082P04AtanValue.hi = N3.frac (819506431315) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639012862628 : Int) * 274877906944 = (409753215657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082P04AtanPositive.lo) = q11EdgeS001G035082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639012862630 : Int) * 549755813888 = (819506431315 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082P04AtanPositive.hi) = q11EdgeS001G035082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082P04 : EV := ⟨⟨((-684196420221 : Rat) / 1099511627776), ((-684196418821 : Rat) / 1099511627776)⟩, ⟨((69087330851 : Rat) / 137438953472), ((1105397295313 : Rat) / 2199023255552)⟩, ⟨((409753215657 : Rat) / 274877906944), ((819506431315 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G035082P04AtU_exact : edge q11EdgeS001G035082P04U q11EdgeS001G035082Y = q11EdgeS001G035082P04 := by
  refine q11Edge082_exact q11EdgeS001G035082P04U q11EdgeS001G035082Y q11EdgeS001G035082P04LogArgument q11EdgeS001G035082P04AtanArgument q11EdgeS001G035082P04LogValue q11EdgeS001G035082P04AtanValue q11EdgeS001G035082P04
    q11EdgeS001G035082P04LogArgument_exact q11EdgeS001G035082P04AtanArgument_exact q11EdgeS001G035082P04LogValue_exact q11EdgeS001G035082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082P04U = N3.frac (8266872944339791492579) (5016804105376814605000) := rfl
  have hBridge5 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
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
  have hInt17 : 0 < (5016804105376814605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5016804105376814604999 rfl
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (8266872944339791492579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8266872944339791492579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082P04LogValue.lo = N3.frac (69087330851) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G035082P04LogValue.hi = N3.frac (1105397295313) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (69087330851 : Int) * (137438953472 : Int) = (69087330851 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) = N3.frac (69087330851) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1105397295313 : Int) * (2199023255552 : Int) = (1105397295313 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) = N3.frac (1105397295313) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082P04AtanValue.lo = N3.frac (409753215657) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G035082P04AtanValue.hi = N3.frac (819506431315) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((69087330851 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-68351622621 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) - (1 : Rat)) = N3.frac (-68351622621) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8266872944339791492579 : Int) * (-68351622621 : Int) * (689504306017022607524165058560000 : Int) = (-565054179747268566094586130029559 : Int) * 5016804105376814605000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) - (1 : Rat))) = N3.frac (-565054179747268566094586130029559) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (409753215657 : Int) * (2154700956303195648513015808 : Int) = (424982042239137683423203125 : Int) * 1003360821075362921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.lo) = N3.frac (424982042239137683423203125) (2154700956303195648513015808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2154700956303195648513015808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (689504306017022607524165058560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-565054179747268566094586130029559 : Int) * 2154700956303195648513015808 + (424982042239137683423203125 : Int) * 689504306017022607524165058560000) * (689504306017022607524165058560000 : Int) = (-429059926230744507399161130029559 : Int) * 689504306017022607524165058560000 * 2154700956303195648513015808 := rfl
  have hBridge57 : ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.lo)) = N3.frac (-429059926230744507399161130029559) (689504306017022607524165058560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1105397295313 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1093625960239 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1093625960239) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8266872944339791492579 : Int) * (-1093625960239 : Int) * (11032068896272361720386640936960000 : Int) = (-9040866861927413670968751917566381 : Int) * 5016804105376814605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9040866861927413670968751917566381) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (819506431315 : Int) * (4309401912606391297026031616 : Int) = (849964084479312532696484375 : Int) * 1003360821075362921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.hi) = N3.frac (849964084479312532696484375) (4309401912606391297026031616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4309401912606391297026031616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11032068896272361720386640936960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9040866861927413670968751917566381 : Int) * 4309401912606391297026031616 + (849964084479312532696484375 : Int) * 11032068896272361720386640936960000) * (11032068896272361720386640936960000 : Int) = (-6864958805660373587265751917566381 : Int) * 11032068896272361720386640936960000 * 4309401912606391297026031616 := rfl
  have hBridge77 : ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.hi)) = N3.frac (-6864958805660373587265751917566381) (11032068896272361720386640936960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (689504306017022607524165058560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-684196420221 : Int) * 689504306017022607524165058560000 ≤ (-429059926230744507399161130029559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395405250037862562974822056329216 rfl
  have hInt80 : (-429059926230744507399161130029559 : Int) * 1099511627776 < ((-684196420221 : Int)+1) * 689504306017022607524165058560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294099055979160044549343002230783 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.lo))) = N3.frac (-684196420221) 1099511627776 := root129_rdn_cert (-684196420221 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11032068896272361720386640936960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-684196418821 : Int)-1) * 11032068896272361720386640936960000 < (-6864958805660373587265751917566381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301868669895362298009717617721343 rfl
  have hInt84 : (-6864958805660373587265751917566381 : Int) * 1099511627776 ≤ (-684196418821 : Int) * 11032068896272361720386640936960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10730200226376999422376923319238656 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.hi))) = N3.frac (-684196418821) 1099511627776 := root129_rup_cert (-684196418821 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082P04.g.lo = N3.frac (-684196420221) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-684196420221 : Int) * 1099511627776 = (-684196420221 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.lo))) = q11EdgeS001G035082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082P04.g.hi = N3.frac (-684196418821) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-684196418821 : Int) * 1099511627776 = (-684196418821 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082P04AtanValue.hi))) = q11EdgeS001G035082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082P04.l.lo = N3.frac (69087330851) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (69087330851 : Int) * 137438953472 = (69087330851 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.lo) = q11EdgeS001G035082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082P04.l.hi = N3.frac (1105397295313) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1105397295313 : Int) * 2199023255552 = (1105397295313 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082P04LogValue.hi) = q11EdgeS001G035082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082P04.a.lo = N3.frac (409753215657) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (409753215657 : Int) * 274877906944 = (409753215657 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G035082P04AtanValue.lo = q11EdgeS001G035082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082P04.a.hi = N3.frac (819506431315) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (819506431315 : Int) * 549755813888 = (819506431315 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G035082P04AtanValue.hi = q11EdgeS001G035082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082P04_exact : edge (q11EdgeS001G035082X - pinnedEdge 4) q11EdgeS001G035082Y = q11EdgeS001G035082P04 := by
  rw [q11EdgeS001G035082P04U_exact]
  exact q11EdgeS001G035082P04AtU_exact

end Li2Lean.P0.Q11Data
end
