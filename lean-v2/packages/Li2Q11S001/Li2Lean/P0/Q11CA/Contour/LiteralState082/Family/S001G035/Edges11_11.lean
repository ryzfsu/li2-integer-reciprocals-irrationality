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
def q11EdgeS001G035082F02U : Rat := ((24571486286814438958829 : Rat) / 5016804105376814605000)
def q11EdgeS001G035082F02LogArgument : Rat := ((604198550388142792562367595055846465557051241 : Rat) / 25168323431725661139517896296541306025000000)
def q11EdgeS001G035082F02AtanArgument : Rat := ((24571486286814438958829 : Rat) / 663786144050000000000)
theorem q11EdgeS001G035082F02U_exact : q11EdgeS001G035082X + frequencyEdge 2 = q11EdgeS001G035082F02U := by
  have hBridge1 : q11EdgeS001G035082X = N3.frac (12029476023372402446329) (5016804105376814605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029476023372402446329 : Int) * 2 + (5 : Int) * 5016804105376814605000) * (5016804105376814605000 : Int) = (24571486286814438958829 : Int) * 5016804105376814605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G035082X + frequencyEdge 2) = N3.frac (24571486286814438958829) (5016804105376814605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G035082F02U = N3.frac (24571486286814438958829) (5016804105376814605000) := rfl
  have hInt9 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24571486286814438958829 : Int) * 5016804105376814605000 = (24571486286814438958829 : Int) * 5016804105376814605000 := rfl
  have hBridge12 : (q11EdgeS001G035082X + frequencyEdge 2) = q11EdgeS001G035082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G035082F02LogArgument_exact : q11EdgeS001G035082F02U ^ 2 + q11EdgeS001G035082Y ^ 2 = q11EdgeS001G035082F02LogArgument := by
  have hBridge1 : q11EdgeS001G035082F02U = N3.frac (24571486286814438958829) (5016804105376814605000) := rfl
  have hInt2 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24571486286814438958829 : Int) * (24571486286814438958829 : Int) * (25168323431725661139517896296541306025000000 : Int) = (603757938343110025211965095055846465557051241 : Int) * 5016804105376814605000 * 5016804105376814605000 := rfl
  have hBridge6 : (q11EdgeS001G035082F02U * q11EdgeS001G035082F02U) = N3.frac (603757938343110025211965095055846465557051241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02U ^ 2) = (q11EdgeS001G035082F02U * q11EdgeS001G035082F02U) := pow_two q11EdgeS001G035082F02U
  have hBridge8 : (q11EdgeS001G035082F02U ^ 2) = N3.frac (603757938343110025211965095055846465557051241) (25168323431725661139517896296541306025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((603757938343110025211965095055846465557051241 : Int) * 1006732937269026445580715851861652241 + (17624481801310694016100000000000000 : Int) * 25168323431725661139517896296541306025000000) * (25168323431725661139517896296541306025000000 : Int) = (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 * 1006732937269026445580715851861652241 := rfl
  have hBridge21 : ((q11EdgeS001G035082F02U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G035082F02LogArgument = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := rfl
  have hInt23 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 = (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 := rfl
  have hBridge26 : ((q11EdgeS001G035082F02U ^ 2) + (q11EdgeS001G035082Y ^ 2)) = q11EdgeS001G035082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G035082F02AtanArgument_exact : q11EdgeS001G035082F02U / q11EdgeS001G035082Y = q11EdgeS001G035082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G035082F02U = N3.frac (24571486286814438958829) (5016804105376814605000) := rfl
  have hBridge2 : q11EdgeS001G035082Y = N3.frac (132757228810000000) (1003360821075362921) := rfl
  have hInt3 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (132757228810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24571486286814438958829 : Int) * 1003360821075362921 * (663786144050000000000 : Int) = (24571486286814438958829 : Int) * 5016804105376814605000 * (132757228810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G035082F02U / q11EdgeS001G035082Y) = N3.frac (24571486286814438958829) (663786144050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G035082F02AtanArgument = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hInt10 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24571486286814438958829 : Int) * 663786144050000000000 = (24571486286814438958829 : Int) * 663786144050000000000 := rfl
  have hBridge13 : (q11EdgeS001G035082F02U / q11EdgeS001G035082Y) = q11EdgeS001G035082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G035082F02LogK : Int := 5
def q11EdgeS001G035082F02LogDown : Rat := ((824850497887 : Rat) / 1099511627776)
def q11EdgeS001G035082F02LogUp : Rat := ((25776578059 : Rat) / 34359738368)
def q11EdgeS001G035082F02LogY : Rat := ((-274661129889 : Rat) / 1924362125663)
theorem q11EdgeS001G035082F02LogK_exact : logRed q11EdgeS001G035082F02LogArgument = q11EdgeS001G035082F02LogK := by
  have hBridge1 : q11EdgeS001G035082F02LogArgument = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := rfl
  have hInt2 : (25168323431725661139517896296541306025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7696590974604486345833913702427202744222361 : Int) * 604198550388142792562367595055846465557051241 + (-184766741511460662361619737935357629851162031 : Int) * 25168323431725661139517896296541306025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G035082F02LogArgument.num = (604198550388142792562367595055846465557051241 : Int) ∧ q11EdgeS001G035082F02LogArgument.den = (25168323431725661139517896296541306025000000 : Nat) := N3.canonical hInt2 (7696590974604486345833913702427202744222361) (-184766741511460662361619737935357629851162031) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 604198550388142792562367595055846465557051241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (604198550388142792562367595055846465557051241 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 604198550388142792562367595055846465557051241 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25168323431725661139517896296541306025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25168323431725661139517896296541306025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25168323431725661139517896296541306025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (402693174907610578232286340744660896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (604198550388142792562367595055846465557051241 : Int) * 1 * (402693174907610578232286340744660896400000000 : Int) = (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G035082F02LogArgument / pow2z (4 : Int)) = N3.frac (604198550388142792562367595055846465557051241) (402693174907610578232286340744660896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (402693174907610578232286340744660896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 402693174907610578232286340744660896399999999 rfl
  have hInt41 : (4 : Int) * 402693174907610578232286340744660896400000000 < (604198550388142792562367595055846465557051241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201822951533986064757957422188895811071153722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G035082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G035082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G035082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 604198550388142792562367595055846465557051241 : Int) - (Nat.log2 25168323431725661139517896296541306025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G035082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G035082F02LogDown_exact : rdn (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK) = q11EdgeS001G035082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogArgument = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604198550388142792562367595055846465557051241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK) = N3.frac (604198550388142792562367595055846465557051241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805386349815221156464572681489321792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (824850497887 : Int) * 805386349815221156464572681489321792800000000 ≤ (604198550388142792562367595055846465557051241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 687717098952395437162407505130276772950870016 rfl
  have hInt18 : (604198550388142792562367595055846465557051241 : Int) * 1099511627776 < ((824850497887 : Int)+1) * 805386349815221156464572681489321792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117669250862825719302165176359045019849129983 rfl
  have hBridge19 : (rdn (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK)) = N3.frac (824850497887) 1099511627776 := root129_rdn_cert (824850497887 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F02LogDown = N3.frac (824850497887) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824850497887 : Int) * 1099511627776 = (824850497887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK)) = q11EdgeS001G035082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F02LogUp_exact : rup (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK) = q11EdgeS001G035082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G035082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G035082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G035082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogArgument = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := rfl
  have hInt10 : (25168323431725661139517896296541306025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (805386349815221156464572681489321792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (604198550388142792562367595055846465557051241 : Int) * 1 * (805386349815221156464572681489321792800000000 : Int) = (604198550388142792562367595055846465557051241 : Int) * 25168323431725661139517896296541306025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK) = N3.frac (604198550388142792562367595055846465557051241) (805386349815221156464572681489321792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (805386349815221156464572681489321792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((824850497888 : Int)-1) * 805386349815221156464572681489321792800000000 < (604198550388142792562367595055846465557051241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687717098952395437162407505130276772950870015 rfl
  have hInt18 : (604198550388142792562367595055846465557051241 : Int) * 1099511627776 ≤ (824850497888 : Int) * 805386349815221156464572681489321792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117669250862825719302165176359045019849129984 rfl
  have hBridge19 : (rup (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK)) = N3.frac (824850497888) 1099511627776 := root129_rup_cert (824850497888 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G035082F02LogUp = N3.frac (25776578059) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (824850497888 : Int) * 34359738368 = (25776578059 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G035082F02LogArgument / pow2z q11EdgeS001G035082F02LogK)) = q11EdgeS001G035082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G035082F02LogY_exact : logCoordinate q11EdgeS001G035082F02LogDown = q11EdgeS001G035082F02LogY := by
  have hBridge1 : q11EdgeS001G035082F02LogDown = N3.frac (824850497887) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((824850497887 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-274661129889 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G035082F02LogDown - (1 : Rat)) = N3.frac (-274661129889) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((824850497887 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1924362125663 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G035082F02LogDown + (1 : Rat)) = N3.frac (1924362125663) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-274661129889 : Int) * 1099511627776 * (1924362125663 : Int) = (-274661129889 : Int) * 1099511627776 * (1924362125663 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G035082F02LogDown - (1 : Rat)) / (q11EdgeS001G035082F02LogDown + (1 : Rat))) = N3.frac (-274661129889) (1924362125663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G035082F02LogDown = ((q11EdgeS001G035082F02LogDown - (1 : Rat)) / (q11EdgeS001G035082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G035082F02LogDown = N3.frac (-274661129889) (1924362125663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt23 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-274661129889 : Int) * 1924362125663 = (-274661129889 : Int) * 1924362125663 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G035082F02LogDown = q11EdgeS001G035082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G035082F02LogH0 : Rat := ((269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148 : Rat) / 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865)
def q11EdgeS001G035082F02LogH1 : Rat := ((73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769 : Rat) / 217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755)
def q11EdgeS001G035082F02LogH2 : Rat := ((3968128584015706423398140767791824583512094152436896190124486753864701135968 : Rat) / 19551565354595325648580730190376771322226642970875337621939735455244792198465)
def q11EdgeS001G035082F02LogH3 : Rat := ((153278053036991894499908743916094295041352173289655 : Rat) / 1055936806338502143049278243213327212578342781243597)
def q11EdgeS001G035082F02LogH4 : Rat := ((41413814123995536997456148 : Rat) / 366613789477935760515767331)
def q11EdgeS001G035082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F02LogP1 : Rat := ((75438736271902129152321 : Rat) / 3703169590686219803189569)
def q11EdgeS001G035082F02LogP2 : Rat := ((5691002930301601951850463250077449406019687041 : Rat) / 13713465017383144714925691470302950812705750405761)
def q11EdgeS001G035082F02LogP3 : Rat := ((429322069181644763783835248765461443534208302590205669335935038772161 : Rat) / 50783286635312534152157740754225380057731540184091786031012299883752707009)
def q11EdgeS001G035082F02LogP4 : Rat := ((32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681 : Rat) / 188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121)
def q11EdgeS001G035082F02LogP5 : Rat := ((2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601 : Rat) / 696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849)
def q11EdgeS001G035082F02LogP6 : Rat := ((184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921 : Rat) / 2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081)
theorem q11EdgeS001G035082F02LogH6_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 6 0 = q11EdgeS001G035082F02LogH6 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G035082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G035082F02LogH5_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 5 1 = q11EdgeS001G035082F02LogH5 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3703169590686219803189569 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH6)) = q11EdgeS001G035082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 5 0 q11EdgeS001G035082F02LogH6 q11EdgeS001G035082F02LogH5 q11EdgeS001G035082F02LogH6_exact hBridge32
theorem q11EdgeS001G035082F02LogH4_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 4 2 = q11EdgeS001G035082F02LogH4 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH4 = N3.frac (41413814123995536997456148) (366613789477935760515767331) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40734865497548417835085259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (1 : Int) * (40734865497548417835085259 : Int) = (75438736271902129152321 : Int) * 3703169590686219803189569 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH5) = N3.frac (75438736271902129152321) (40734865497548417835085259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40734865497548417835085259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (366613789477935760515767331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40734865497548417835085259 + (75438736271902129152321 : Int) * 9) * (366613789477935760515767331 : Int) = (41413814123995536997456148 : Int) * 9 * 40734865497548417835085259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH5)) = N3.frac (41413814123995536997456148) (366613789477935760515767331) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (366613789477935760515767331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366613789477935760515767331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41413814123995536997456148 : Int) * 366613789477935760515767331 = (41413814123995536997456148 : Int) * 366613789477935760515767331 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH5)) = q11EdgeS001G035082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 4 1 q11EdgeS001G035082F02LogH5 q11EdgeS001G035082F02LogH4 q11EdgeS001G035082F02LogH5_exact hBridge32
theorem q11EdgeS001G035082F02LogH3_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 3 3 = q11EdgeS001G035082F02LogH3 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH3 = N3.frac (153278053036991894499908743916094295041352173289655) (1055936806338502143049278243213327212578342781243597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH4 = N3.frac (41413814123995536997456148) (366613789477935760515767331) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (366613789477935760515767331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (150848115191214591864182606173332458939763254463371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (41413814123995536997456148 : Int) * (150848115191214591864182606173332458939763254463371 : Int) = (347133977968186090818019677537405157369845546612 : Int) * 3703169590686219803189569 * 366613789477935760515767331 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH4) = N3.frac (347133977968186090818019677537405157369845546612) (150848115191214591864182606173332458939763254463371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (150848115191214591864182606173332458939763254463371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1055936806338502143049278243213327212578342781243597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 150848115191214591864182606173332458939763254463371 + (347133977968186090818019677537405157369845546612 : Int) * 7) * (1055936806338502143049278243213327212578342781243597 : Int) = (153278053036991894499908743916094295041352173289655 : Int) * 7 * 150848115191214591864182606173332458939763254463371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH4)) = N3.frac (153278053036991894499908743916094295041352173289655) (1055936806338502143049278243213327212578342781243597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1055936806338502143049278243213327212578342781243597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1055936806338502143049278243213327212578342781243597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (153278053036991894499908743916094295041352173289655 : Int) * 1055936806338502143049278243213327212578342781243597 = (153278053036991894499908743916094295041352173289655 : Int) * 1055936806338502143049278243213327212578342781243597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH4)) = q11EdgeS001G035082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 3 2 q11EdgeS001G035082F02LogH4 q11EdgeS001G035082F02LogH3 q11EdgeS001G035082F02LogH4_exact hBridge32
theorem q11EdgeS001G035082F02LogH2_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 2 4 = q11EdgeS001G035082F02LogH2 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH2 = N3.frac (3968128584015706423398140767791824583512094152436896190124486753864701135968) (19551565354595325648580730190376771322226642970875337621939735455244792198465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH3 = N3.frac (153278053036991894499908743916094295041352173289655) (1055936806338502143049278243213327212578342781243597) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1055936806338502143049278243213327212578342781243597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3910313070919065129716146038075354264445328594175067524387947091048958439693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (153278053036991894499908743916094295041352173289655 : Int) * (3910313070919065129716146038075354264445328594175067524387947091048958439693 : Int) = (11563102619328258736398945943294063813353111652365733147307932563148539255 : Int) * 3703169590686219803189569 * 1055936806338502143049278243213327212578342781243597 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH3) = N3.frac (11563102619328258736398945943294063813353111652365733147307932563148539255) (3910313070919065129716146038075354264445328594175067524387947091048958439693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3910313070919065129716146038075354264445328594175067524387947091048958439693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19551565354595325648580730190376771322226642970875337621939735455244792198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3910313070919065129716146038075354264445328594175067524387947091048958439693 + (11563102619328258736398945943294063813353111652365733147307932563148539255 : Int) * 5) * (19551565354595325648580730190376771322226642970875337621939735455244792198465 : Int) = (3968128584015706423398140767791824583512094152436896190124486753864701135968 : Int) * 5 * 3910313070919065129716146038075354264445328594175067524387947091048958439693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH3)) = N3.frac (3968128584015706423398140767791824583512094152436896190124486753864701135968) (19551565354595325648580730190376771322226642970875337621939735455244792198465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19551565354595325648580730190376771322226642970875337621939735455244792198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19551565354595325648580730190376771322226642970875337621939735455244792198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3968128584015706423398140767791824583512094152436896190124486753864701135968 : Int) * 19551565354595325648580730190376771322226642970875337621939735455244792198465 = (3968128584015706423398140767791824583512094152436896190124486753864701135968 : Int) * 19551565354595325648580730190376771322226642970875337621939735455244792198465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH3)) = q11EdgeS001G035082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 2 3 q11EdgeS001G035082F02LogH3 q11EdgeS001G035082F02LogH2 q11EdgeS001G035082F02LogH3_exact hBridge32
theorem q11EdgeS001G035082F02LogH1_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 1 5 = q11EdgeS001G035082F02LogH1 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH1 = N3.frac (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769) (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH2 = N3.frac (3968128584015706423398140767791824583512094152436896190124486753864701135968) (19551565354595325648580730190376771322226642970875337621939735455244792198465) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19551565354595325648580730190376771322226642970875337621939735455244792198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (3968128584015706423398140767791824583512094152436896190124486753864701135968 : Int) * (72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585 : Int) = (299350605742557307472291824279071065236598756515125978027395269000473356699253220101842817603781728 : Int) * 3703169590686219803189569 * 19551565354595325648580730190376771322226642970875337621939735455244792198465 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH2) = N3.frac (299350605742557307472291824279071065236598756515125978027395269000473356699253220101842817603781728) (72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585 + (299350605742557307472291824279071065236598756515125978027395269000473356699253220101842817603781728 : Int) * 3) * (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 : Int) = (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769 : Int) * 3 * 72402762271451648027649586904993367391566096291506756586158736552339161094848523009071889214665811585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH2)) = N3.frac (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769) (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769 : Int) * 217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 = (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769 : Int) * 217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH2)) = q11EdgeS001G035082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 1 4 q11EdgeS001G035082F02LogH2 q11EdgeS001G035082F02LogH1 q11EdgeS001G035082F02LogH2_exact hBridge32
theorem q11EdgeS001G035082F02LogH0_exact : hsum (q11EdgeS001G035082F02LogY ^ 2) 0 6 = q11EdgeS001G035082F02LogH0 := by
  have hBridge1 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt2 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge6 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge8 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G035082F02LogH0 = N3.frac (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148) (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G035082F02LogH1 = N3.frac (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769) (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755) := rfl
  have hInt19 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (75438736271902129152321 : Int) * (73300814088679319950066462377830580587275892561052134520240922359340581164946282669377417667477156769 : Int) * (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) = (1843240260850535741894317411090686975931613965639164407222910228367571267091659887339949795947950235439564868295216399070283 : Int) * 3703169590686219803189569 * 217208286814354944082948760714980102174698288874520269758476209657017483284545569027215667643997434755 := rfl
  have hBridge23 : ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH1) = N3.frac (1843240260850535741894317411090686975931613965639164407222910228367571267091659887339949795947950235439564868295216399070283) (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 + (1843240260850535741894317411090686975931613965639164407222910228367571267091659887339949795947950235439564868295216399070283 : Int) * 1) * (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) = (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148 : Int) * 1 * 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH1)) = N3.frac (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148) (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148 : Int) * 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 = (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148 : Int) * 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G035082F02LogY ^ 2) * q11EdgeS001G035082F02LogH1)) = q11EdgeS001G035082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 0 5 q11EdgeS001G035082F02LogH1 q11EdgeS001G035082F02LogH0 q11EdgeS001G035082F02LogH1_exact hBridge32
theorem q11EdgeS001G035082F02LogP0_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F02LogP0 := by
  have hBridge1 : q11EdgeS001G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G035082F02LogP1_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F02LogP1 := by
  have hBridge1 : q11EdgeS001G035082F02LogP1 = N3.frac (75438736271902129152321) (3703169590686219803189569) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (75438736271902129152321 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP0 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (75438736271902129152321 : Int) * 3703169590686219803189569 = (75438736271902129152321 : Int) * 3703169590686219803189569 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP0 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 0 q11EdgeS001G035082F02LogP0 q11EdgeS001G035082F02LogP1 q11EdgeS001G035082F02LogP0_exact hBridge19
theorem q11EdgeS001G035082F02LogP2_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F02LogP2 := by
  have hBridge1 : q11EdgeS001G035082F02LogP2 = N3.frac (5691002930301601951850463250077449406019687041) (13713465017383144714925691470302950812705750405761) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP1 = N3.frac (75438736271902129152321) (3703169590686219803189569) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13713465017383144714925691470302950812705750405761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75438736271902129152321 : Int) * (75438736271902129152321 : Int) * (13713465017383144714925691470302950812705750405761 : Int) = (5691002930301601951850463250077449406019687041 : Int) * 3703169590686219803189569 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP1 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (5691002930301601951850463250077449406019687041) (13713465017383144714925691470302950812705750405761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13713465017383144714925691470302950812705750405761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13713465017383144714925691470302950812705750405761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5691002930301601951850463250077449406019687041 : Int) * 13713465017383144714925691470302950812705750405761 = (5691002930301601951850463250077449406019687041 : Int) * 13713465017383144714925691470302950812705750405761 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP1 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 1 q11EdgeS001G035082F02LogP1 q11EdgeS001G035082F02LogP2 q11EdgeS001G035082F02LogP1_exact hBridge19
theorem q11EdgeS001G035082F02LogP3_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F02LogP3 := by
  have hBridge1 : q11EdgeS001G035082F02LogP3 = N3.frac (429322069181644763783835248765461443534208302590205669335935038772161) (50783286635312534152157740754225380057731540184091786031012299883752707009) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP2 = N3.frac (5691002930301601951850463250077449406019687041) (13713465017383144714925691470302950812705750405761) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (13713465017383144714925691470302950812705750405761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50783286635312534152157740754225380057731540184091786031012299883752707009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5691002930301601951850463250077449406019687041 : Int) * (75438736271902129152321 : Int) * (50783286635312534152157740754225380057731540184091786031012299883752707009 : Int) = (429322069181644763783835248765461443534208302590205669335935038772161 : Int) * 13713465017383144714925691470302950812705750405761 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP2 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (429322069181644763783835248765461443534208302590205669335935038772161) (50783286635312534152157740754225380057731540184091786031012299883752707009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50783286635312534152157740754225380057731540184091786031012299883752707009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50783286635312534152157740754225380057731540184091786031012299883752707009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (429322069181644763783835248765461443534208302590205669335935038772161 : Int) * 50783286635312534152157740754225380057731540184091786031012299883752707009 = (429322069181644763783835248765461443534208302590205669335935038772161 : Int) * 50783286635312534152157740754225380057731540184091786031012299883752707009 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP2 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 2 q11EdgeS001G035082F02LogP2 q11EdgeS001G035082F02LogP3 q11EdgeS001G035082F02LogP2_exact hBridge19
theorem q11EdgeS001G035082F02LogP4_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F02LogP4 := by
  have hBridge1 : q11EdgeS001G035082F02LogP4 = N3.frac (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681) (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP3 = N3.frac (429322069181644763783835248765461443534208302590205669335935038772161) (50783286635312534152157740754225380057731540184091786031012299883752707009) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (50783286635312534152157740754225380057731540184091786031012299883752707009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (429322069181644763783835248765461443534208302590205669335935038772161 : Int) * (75438736271902129152321 : Int) * (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 : Int) = (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681 : Int) * 50783286635312534152157740754225380057731540184091786031012299883752707009 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP3 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681) (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681 : Int) * 188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 = (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681 : Int) * 188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP3 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 3 q11EdgeS001G035082F02LogP3 q11EdgeS001G035082F02LogP4 q11EdgeS001G035082F02LogP3_exact hBridge19
theorem q11EdgeS001G035082F02LogP5_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F02LogP5 := by
  have hBridge1 : q11EdgeS001G035082F02LogP5 = N3.frac (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601) (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP4 = N3.frac (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681) (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32387514352701420083440374293456183745847204199679016019064177602236288835263082871583335681 : Int) * (75438736271902129152321 : Int) * (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 : Int) = (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601 : Int) * 188059122782991293578310615337645110107963886471446121003009705330751067778827332491095816141989121 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP4 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601) (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601 : Int) * 696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 = (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601 : Int) * 696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP4 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 4 q11EdgeS001G035082F02LogP4 q11EdgeS001G035082F02LogP5 q11EdgeS001G035082F02LogP4_exact hBridge19
theorem q11EdgeS001G035082F02LogP6_exact : (q11EdgeS001G035082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F02LogP6 := by
  have hBridge1 : q11EdgeS001G035082F02LogP6 = N3.frac (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921) (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081) := rfl
  have hBridge2 : q11EdgeS001G035082F02LogP5 = N3.frac (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601) (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849) := rfl
  have hBridge3 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hInt4 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge8 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge10 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge9.trans hBridge8
  have hInt11 : (696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2443273153755887426950627963793855996647786715422265669143611024300178279785195891212693422001389834668010123265601 : Int) * (75438736271902129152321 : Int) * (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 : Int) = (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921 : Int) * 696414824741099421838109431369427306026167852180414011405412567530003298170157817944916660954065023798114927410983898678849 * 3703169590686219803189569 := rfl
  have hBridge15 : (q11EdgeS001G035082F02LogP5 * (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921) (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921 : Int) * 2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 = (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921 : Int) * 2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 := rfl
  have hBridge19 : (q11EdgeS001G035082F02LogP5 * (q11EdgeS001G035082F02LogY ^ 2)) = q11EdgeS001G035082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02LogY ^ 2) 5 q11EdgeS001G035082F02LogP5 q11EdgeS001G035082F02LogP6 q11EdgeS001G035082F02LogP5_exact hBridge19
def q11EdgeS001G035082F02LogPositive : QI := ⟨((1747298069117 : Rat) / 549755813888), ((1747298069141 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082F02LogPositive_exact : logPos q11EdgeS001G035082F02LogArgument q11EdgeS001G035082F02LogK = q11EdgeS001G035082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G035082F02LogArgument q11EdgeS001G035082F02LogK q11EdgeS001G035082F02LogDown q11EdgeS001G035082F02LogUp q11EdgeS001G035082F02LogY q11EdgeS001G035082F02LogH0 q11EdgeS001G035082F02LogP6 q11EdgeS001G035082F02LogPositive
    q11EdgeS001G035082F02LogDown_exact q11EdgeS001G035082F02LogUp_exact q11EdgeS001G035082F02LogY_exact q11EdgeS001G035082F02LogH0_exact q11EdgeS001G035082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02LogDown = N3.frac (824850497887) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G035082F02LogUp = N3.frac (25776578059) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G035082F02LogY = N3.frac (-274661129889) (1924362125663) := rfl
  have hBridge7 : q11EdgeS001G035082F02LogH0 = N3.frac (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148) (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865) := rfl
  have hBridge8 : q11EdgeS001G035082F02LogP6 = N3.frac (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921) (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (824850497887 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 824850497886 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G035082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1924362125663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1924362125662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-274661129889 : Int) * 1 < (0 : Int) * 1924362125663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274661129888 rfl
  have hBridge16 : q11EdgeS001G035082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G035082F02LogY) = N3.frac (274661129889) (1924362125663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-274661129889) (1924362125663))
  have hInt18 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-274661129889 : Int) * (269962947786173813149566448488320199796006237055098558798306748727418841062602419796132864263262984397713811921524017390427148 : Int) * (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) = (-74148328267115610691803486492286942095593300379244550107798433665486871760801290003991353531313680848626253730827024815305205722019826572 : Int) * 1924362125663 * 268119707525323277407672131077229512820074623089459394391083838499051269795510759908792914467315034162274247053228800991356865 := rfl
  have hBridge22 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0) = N3.frac (-74148328267115610691803486492286942095593300379244550107798433665486871760801290003991353531313680848626253730827024815305205722019826572) (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-74148328267115610691803486492286942095593300379244550107798433665486871760801290003991353531313680848626253730827024815305205722019826572 : Int) * (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) = (-148296656534231221383606972984573884191186600758489100215596867330973743521602580007982707062627361697252507461654049630610411444039653144 : Int) * 1 * 515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) = N3.frac (-148296656534231221383606972984573884191186600758489100215596867330973743521602580007982707062627361697252507461654049630610411444039653144) (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4962818696810368717377462929417317317574302718989743291180936715615691781372568378629936684227913872263180813856406060266613921403538548979896957769969774516703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (274661129889 : Int) * (184317439086408972654379655720320510956160231690041438663006907872463107246362713731058980169243995982485675072224793436271314350468609921 : Int) * (4962818696810368717377462929417317317574302718989743291180936715615691781372568378629936684227913872263180813856406060266613921403538548979896957769969774516703 : Int) = (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 1924362125663 * 2578942201484312646089604182507962083576927527389492941990688418415980495335706791788142827469323206333121697693746895322864312663854527735397726081 := rfl
  have hBridge32 : ((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) = N3.frac (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769) (4962818696810368717377462929417317317574302718989743291180936715615691781372568378629936684227913872263180813856406060266613921403538548979896957769969774516703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1924362125663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-274661129889 : Int) * (-274661129889 : Int) * (3703169590686219803189569 : Int) = (75438736271902129152321 : Int) * 1924362125663 * 1924362125663 := rfl
  have hBridge37 : (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) = N3.frac (75438736271902129152321) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G035082F02LogY ^ 2) = (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogY) := pow_two q11EdgeS001G035082F02LogY
  have hBridge39 : (q11EdgeS001G035082F02LogY ^ 2) = N3.frac (75438736271902129152321) (3703169590686219803189569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3703169590686219803189569 - (75438736271902129152321 : Int) * 1) * (3703169590686219803189569 : Int) = (3627730854414317674037248 : Int) * 1 * 3703169590686219803189569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2)) = N3.frac (3627730854414317674037248) (3703169590686219803189569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4962818696810368717377462929417317317574302718989743291180936715615691781372568378629936684227913872263180813856406060266613921403538548979896957769969774516703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3703169590686219803189569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4861719149067386223767755082641255584565150457117805544478488883428881093862889977998356125288156181458946703075920802913863294511091015143488514433920821886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3627730854414317674037248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 3703169590686219803189569 * (4861719149067386223767755082641255584565150457117805544478488883428881093862889977998356125288156181458946703075920802913863294511091015143488514433920821886976 : Int) = (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 4962818696810368717377462929417317317574302718989743291180936715615691781372568378629936684227913872263180813856406060266613921403538548979896957769969774516703 * (3627730854414317674037248 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))) = N3.frac (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769) (4861719149067386223767755082641255584565150457117805544478488883428881093862889977998356125288156181458946703075920802913863294511091015143488514433920821886976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4861719149067386223767755082641255584565150457117805544478488883428881093862889977998356125288156181458946703075920802913863294511091015143488514433920821886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * (2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 : Int) = (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 1 * 4861719149067386223767755082641255584565150457117805544478488883428881093862889977998356125288156181458946703075920802913863294511091015143488514433920821886976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2)))) = N3.frac (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769) (2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G035082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G035082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G035082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G035082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((25776578059 : Int) * 1099511627776 - (824850497887 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (824850497887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (824850497887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (824850497887 : Int) = (1 : Int) * 1099511627776 * (824850497887 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) / q11EdgeS001G035082F02LogDown) = N3.frac (1) (824850497887) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-148296656534231221383606972984573884191186600758489100215596867330973743521602580007982707062627361697252507461654049630610411444039653144 : Int) * 2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 - (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495) * (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) = (-268990178277347179283011668123180500111057724956788659117350183096903475144791434119239946283741741958971675671308729870332312568161324904276327204876914214229921 : Int) * 515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 * 2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) = N3.frac (-268990178277347179283011668123180500111057724956788659117350183096903475144791434119239946283741741958971675671308729870332312568161324904276327204876914214229921) (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G035082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-268990178277347179283011668123180500111057724956788659117350183096903475144791434119239946283741741958971675671308729870332312568161324904276327204876914214229921 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) * (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Int) = (56734580670187372665559811988297588850195873946595295535429132593011430293275257781760277696565883082973226265650193222766158373170639149720205403792195374082230928457725668771 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogK : Rat) * L2.lo)) = N3.frac (56734580670187372665559811988297588850195873946595295535429132593011430293275257781760277696565883082973226265650193222766158373170639149720205403792195374082230928457725668771) (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-148296656534231221383606972984573884191186600758489100215596867330973743521602580007982707062627361697252507461654049630610411444039653144 : Int) * 2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 + (50624836077720020332799619724518053716440772980914805572412566822462846145753766438892914365784600383478892170094183446205910114658808537529055028769 : Int) * 515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495) * (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) = (-268990178238366055503167252466924792923178823595129263922045782806145798691495042587009546125794197897317533376029982899359791314582774115989044630979541842077791 : Int) * 515959410305572959513481766384342547307356711346715620399950754988479696952508393272873172888795304476791532541714189383220298422007726495 * 2430859574533693111883877541320627792282575228558902772239244441714440546931444988999178062644078090729473351537960401456931647255545507571744257216960410943488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) = N3.frac (-268990178238366055503167252466924792923178823595129263922045782806145798691495042587009546125794197897317533376029982899359791314582774115989044630979541842077791) (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (824850497887 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-268990178238366055503167252466924792923178823595129263922045782806145798691495042587009546125794197897317533376029982899359791314582774115989044630979541842077791 : Int) * 824850497887 + (1 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) * (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) = (-268990178237231448760984401278366796759229735130670291795100371884351167557959795659561986745686679596382810981116097703442283628602572340431472231898408935827551 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 * 824850497887 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) / q11EdgeS001G035082F02LogDown)) = N3.frac (-268990178237231448760984401278366796759229735130670291795100371884351167557959795659561986745686679596382810981116097703442283628602572340431472231898408935827551) (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G035082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-268990178237231448760984401278366796759229735130670291795100371884351167557959795659561986745686679596382810981116097703442283628602572340431472231898408935827551 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880) * (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Int) = (56734580670952519503303698392826989915873601723945922973447812565231435241383781799284582231304387377681712488123003634058125100260889667310717648854936279471596652928677679709 : Int) * 935880936195471848075292853408441700028791462995177567312109110060059610568606320764683554117970064930847240342114754560918684193385020415121539028529758213242880 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) / q11EdgeS001G035082F02LogDown)) + ((q11EdgeS001G035082F02LogK : Rat) * L2.hi)) = N3.frac (56734580670952519503303698392826989915873601723945922973447812565231435241383781799284582231304387377681712488123003634058125100260889667310717648854936279471596652928677679709) (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3494596138234 : Int) * 17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 ≤ (56734580670187372665559811988297588850195873946595295535429132593011430293275257781760277696565883082973226265650193222766158373170639149720205403792195374082230928457725668771 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 603600396477576437127308503634455675748907394332578679020100925736298989793556623385712413635811205843230177474347419191273892061859118315686687388182027685751273260419383296 rfl
  have hInt115 : (56734580670187372665559811988297588850195873946595295535429132593011430293275257781760277696565883082973226265650193222766158373170639149720205403792195374082230928457725668771 : Int) * 1099511627776 < ((3494596138234 : Int)+1) * 17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17246911844799581309670116831456976896211378993972657513914109089752508890009267793054937651175324370993303184763864299576248618340534612136307999282688909914248726739580616703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogK : Rat) * L2.lo))) = N3.frac (3494596138234) 1099511627776 := root129_rdn_cert (3494596138234 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3494596138282 : Int)-1) * 17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 < (56734580670952519503303698392826989915873601723945922973447812565231435241383781799284582231304387377681712488123003634058125100260889667310717648854936279471596652928677679709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2917370111890658374206102728004677897414326214833842161540331083339983448000037683346354946006948966475209373348783932550218558719993769666408546658766753723713248081355997183 rfl
  have hInt119 : (56734580670952519503303698392826989915873601723945922973447812565231435241383781799284582231304387377681712488123003634058125100260889667310717648854936279471596652928677679709 : Int) * 1099511627776 ≤ (3494596138282 : Int) * 17850512241277157746797425335091432571960286388305236192934210015488807879802824416440650064811135576836533362238211718767522510402393730451994686670870937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14933142129386499372591322607086754674545960173471394031393878932148824431802786733094295118804186610361323988889427786217303951682399960785586140012104183876286751918644002816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) / q11EdgeS001G035082F02LogDown)) + ((q11EdgeS001G035082F02LogK : Rat) * L2.hi))) = N3.frac (3494596138282) 1099511627776 := root129_rup_cert (3494596138282 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G035082F02LogPositive.lo = N3.frac (1747298069117) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G035082F02LogPositive.hi = N3.frac (1747298069141) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3494596138234 : Int) * 549755813888 = (1747298069117 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogK : Rat) * L2.lo))) = q11EdgeS001G035082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3494596138282 : Int) * 549755813888 = (1747298069141 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G035082F02LogY * q11EdgeS001G035082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G035082F02LogY) * q11EdgeS001G035082F02LogP6) / ((1 : Rat) - (q11EdgeS001G035082F02LogY ^ 2))))) + ((q11EdgeS001G035082F02LogUp - q11EdgeS001G035082F02LogDown) / q11EdgeS001G035082F02LogDown)) + ((q11EdgeS001G035082F02LogK : Rat) * L2.hi))) = q11EdgeS001G035082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G035082F02LogValue : QI := ⟨((1747298069117 : Rat) / 549755813888), ((1747298069141 : Rat) / 549755813888)⟩
theorem q11EdgeS001G035082F02LogValue_exact : logI q11EdgeS001G035082F02LogArgument = q11EdgeS001G035082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G035082F02LogArgument q11EdgeS001G035082F02LogK q11EdgeS001G035082F02LogPositive q11EdgeS001G035082F02LogValue q11EdgeS001G035082F02LogK_exact q11EdgeS001G035082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02LogArgument = N3.frac (604198550388142792562367595055846465557051241) (25168323431725661139517896296541306025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25168323431725661139517896296541306025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25168323431725661139517896296541306024999999 rfl
  have hInt7 : (0 : Int) * 25168323431725661139517896296541306025000000 < (604198550388142792562367595055846465557051241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 604198550388142792562367595055846465557051240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G035082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F02LogPositive.lo = N3.frac (1747298069117) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G035082F02LogPositive.hi = N3.frac (1747298069141) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G035082F02LogValue.lo = N3.frac (1747298069117) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G035082F02LogValue.hi = N3.frac (1747298069141) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1747298069117 : Int) * 549755813888 = (1747298069117 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G035082F02LogPositive.lo = q11EdgeS001G035082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747298069141 : Int) * 549755813888 = (1747298069141 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G035082F02LogPositive.hi = q11EdgeS001G035082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G035082F02AtanMagnitude : Rat := ((24571486286814438958829 : Rat) / 663786144050000000000)
def q11EdgeS001G035082F02AtanReduced : Rat := ((663786144050000000000 : Rat) / 24571486286814438958829)
def q11EdgeS001G035082F02AtanRatio : Rat := ((663786144050000000000 : Rat) / 24571486286814438958829)
def q11EdgeS001G035082F02AtanDown : Rat := ((14851372343 : Rat) / 549755813888)
def q11EdgeS001G035082F02AtanUp : Rat := ((29702744687 : Rat) / 1099511627776)
def q11EdgeS001G035082F02AtanIndex : Nat := 0
theorem q11EdgeS001G035082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G035082F02AtanArgument = q11EdgeS001G035082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G035082F02AtanArgument = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (0 : Int) * 663786144050000000000 ≤ (24571486286814438958829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24571486286814438958829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G035082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G035082F02AtanMagnitude = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24571486286814438958829 : Int) * 663786144050000000000 = (24571486286814438958829 : Int) * 663786144050000000000 := rfl
  have hBridge11 : q11EdgeS001G035082F02AtanArgument = q11EdgeS001G035082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G035082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G035082F02AtanMagnitude = q11EdgeS001G035082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G035082F02AtanMagnitude = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt5 : (1 : Int) * 663786144050000000000 < (24571486286814438958829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23907700142764438958828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (663786144050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 663786144050000000000 * (24571486286814438958829 : Int) = (663786144050000000000 : Int) * 1 * (24571486286814438958829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G035082F02AtanMagnitude) = N3.frac (663786144050000000000) (24571486286814438958829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G035082F02AtanReduced = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hInt14 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (663786144050000000000 : Int) * 24571486286814438958829 = (663786144050000000000 : Int) * 24571486286814438958829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G035082F02AtanMagnitude) = q11EdgeS001G035082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G035082F02AtanIndex_exact : atIdx q11EdgeS001G035082F02AtanReduced = q11EdgeS001G035082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G035082F02AtanReduced = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24571486286814438958829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24571486286814438958828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (663786144050000000000 : Int) * 8 < (1 : Int) * 24571486286814438958829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19261197134414438958828 rfl
  have hBridge13 : q11EdgeS001G035082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G035082F02AtanIndex]
theorem q11EdgeS001G035082F02AtanRatio_exact : (q11EdgeS001G035082F02AtanReduced - (q11EdgeS001G035082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G035082F02AtanReduced * ((q11EdgeS001G035082F02AtanIndex : Rat) / 4)) = q11EdgeS001G035082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G035082F02AtanReduced = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G035082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G035082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G035082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((663786144050000000000 : Int) * 1 - (0 : Int) * 24571486286814438958829) * (24571486286814438958829 : Int) = (663786144050000000000 : Int) * 24571486286814438958829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G035082F02AtanReduced - ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (663786144050000000000) (24571486286814438958829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (663786144050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24571486286814438958829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G035082F02AtanReduced * ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G035082F02AtanReduced * ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (663786144050000000000 : Int) * 1 * (24571486286814438958829 : Int) = (663786144050000000000 : Int) * 24571486286814438958829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F02AtanReduced - ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F02AtanReduced * ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (663786144050000000000) (24571486286814438958829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G035082F02AtanRatio = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hInt35 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (24571486286814438958829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (663786144050000000000 : Int) * 24571486286814438958829 = (663786144050000000000 : Int) * 24571486286814438958829 := rfl
  have hBridge38 : ((q11EdgeS001G035082F02AtanReduced - ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G035082F02AtanReduced * ((q11EdgeS001G035082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G035082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G035082F02AtanDown_exact : rdn q11EdgeS001G035082F02AtanRatio = q11EdgeS001G035082F02AtanDown := by
  have hBridge1 : q11EdgeS001G035082F02AtanRatio = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hInt2 : 0 < (24571486286814438958829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (29702744686 : Int) * 24571486286814438958829 ≤ (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6770468480370547467306 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 < ((29702744686 : Int)+1) * 24571486286814438958829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17801017806443891491522 rfl
  have hBridge5 : (rdn q11EdgeS001G035082F02AtanRatio) = N3.frac (29702744686) 1099511627776 := root129_rdn_cert (29702744686 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29702744686 : Int) * 549755813888 = (14851372343 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G035082F02AtanRatio) = q11EdgeS001G035082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G035082F02AtanUp_exact : rup q11EdgeS001G035082F02AtanRatio = q11EdgeS001G035082F02AtanUp := by
  have hBridge1 : q11EdgeS001G035082F02AtanRatio = N3.frac (663786144050000000000) (24571486286814438958829) := rfl
  have hInt2 : 0 < (24571486286814438958829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((29702744687 : Int)-1) * 24571486286814438958829 < (663786144050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6770468480370547467305 rfl
  have hInt4 : (663786144050000000000 : Int) * 1099511627776 ≤ (29702744687 : Int) * 24571486286814438958829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17801017806443891491523 rfl
  have hBridge5 : (rup q11EdgeS001G035082F02AtanRatio) = N3.frac (29702744687) 1099511627776 := root129_rup_cert (29702744687 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G035082F02AtanUp = N3.frac (29702744687) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29702744687 : Int) * 1099511627776 = (29702744687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G035082F02AtanRatio) = q11EdgeS001G035082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G035082F02AtanH0 : Rat := ((8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G035082F02AtanH1 : Rat := ((9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G035082F02AtanH2 : Rat := ((19121673717121360663349120746776222168563062017588057023194659651503854837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G035082F02AtanH3 : Rat := ((9037911536875038710843279718350034774000320986015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G035082F02AtanH4 : Rat := ((3322560934595996402655143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G035082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G035082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G035082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G035082F02AtanP1 : Rat := ((220563260470425309649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G035082F02AtanP2 : Rat := ((48648151869344679986685763438357532503201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G035082F02AtanP3 : Rat := ((10729994992163078588508217853000409877211278147049912508686449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G035082F02AtanP4 : Rat := ((2366642680302824281838106639752071420332786997091121676551683557020921173075246401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G035082F02AtanP5 : Rat := ((521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G035082F02AtanP6 : Rat := ((115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G035082F02AtanH6_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 6 0 = q11EdgeS001G035082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G035082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G035082F02AtanH5_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 5 1 = q11EdgeS001G035082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-220563260470425309649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH6)) = q11EdgeS001G035082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 5 0 q11EdgeS001G035082F02AtanH6 q11EdgeS001G035082F02AtanH5 q11EdgeS001G035082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d491294a851e85c0 : q11EdgeS001G035082F02AtanH4 = N3.frac (3322560934595996402655143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanH4_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 4 2 = q11EdgeS001G035082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH4 = N3.frac (3322560934595996402655143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d491294a851e85c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-220563260470425309649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-220563260470425309649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH5) = N3.frac (-220563260470425309649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-220563260470425309649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322560934595996402655143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH5)) = N3.frac (3322560934595996402655143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322560934595996402655143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322560934595996402655143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH5)) = q11EdgeS001G035082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 4 1 q11EdgeS001G035082F02AtanH5 q11EdgeS001G035082F02AtanH4 q11EdgeS001G035082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d2554aab34af237d : q11EdgeS001G035082F02AtanH3 = N3.frac (9037911536875038710843279718350034774000320986015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanH3_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 3 3 = q11EdgeS001G035082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH3 = N3.frac (9037911536875038710843279718350034774000320986015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2554aab34af237d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH4 = N3.frac (3322560934595996402655143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d491294a851e85c0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-220563260470425309649 : Int) * (3322560934595996402655143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-732834872846156506002883440280915731537374807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH4) = N3.frac (-732834872846156506002883440280915731537374807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-732834872846156506002883440280915731537374807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037911536875038710843279718350034774000320986015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH4)) = N3.frac (9037911536875038710843279718350034774000320986015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037911536875038710843279718350034774000320986015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037911536875038710843279718350034774000320986015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH4)) = q11EdgeS001G035082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 3 2 q11EdgeS001G035082F02AtanH4 q11EdgeS001G035082F02AtanH3 q11EdgeS001G035082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8c5e59fdfc361252 : q11EdgeS001G035082F02AtanH2 = N3.frac (19121673717121360663349120746776222168563062017588057023194659651503854837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanH2_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 2 4 = q11EdgeS001G035082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH2 = N3.frac (19121673717121360663349120746776222168563062017588057023194659651503854837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8c5e59fdfc361252
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH3 = N3.frac (9037911536875038710843279718350034774000320986015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d2554aab34af237d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-220563260470425309649 : Int) * (9037911536875038710843279718350034774000320986015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-1993431236416431084004500691138477126282410653650901543171499373558735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH3) = N3.frac (-1993431236416431084004500691138477126282410653650901543171499373558735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-1993431236416431084004500691138477126282410653650901543171499373558735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19121673717121360663349120746776222168563062017588057023194659651503854837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH3)) = N3.frac (19121673717121360663349120746776222168563062017588057023194659651503854837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19121673717121360663349120746776222168563062017588057023194659651503854837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19121673717121360663349120746776222168563062017588057023194659651503854837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH3)) = q11EdgeS001G035082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 2 3 q11EdgeS001G035082F02AtanH3 q11EdgeS001G035082F02AtanH2 q11EdgeS001G035082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a1933cfb1861dfd4 : q11EdgeS001G035082F02AtanH1 = N3.frac (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanH1_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 1 5 = q11EdgeS001G035082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH1 = N3.frac (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1933cfb1861dfd4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH2 = N3.frac (19121673717121360663349120746776222168563062017588057023194659651503854837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_8c5e59fdfc361252
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-220563260470425309649 : Int) * (19121673717121360663349120746776222168563062017588057023194659651503854837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4217538700699924402928005513010816224676632906338095917109162156586771067177355960212871422213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH2) = N3.frac (-4217538700699924402928005513010816224676632906338095917109162156586771067177355960212871422213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4217538700699924402928005513010816224676632906338095917109162156586771067177355960212871422213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH2)) = N3.frac (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH2)) = q11EdgeS001G035082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 1 4 q11EdgeS001G035082F02AtanH2 q11EdgeS001G035082F02AtanH1 q11EdgeS001G035082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe4b1239613e7c19 : q11EdgeS001G035082F02AtanH0 = N3.frac (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanH0_exact : hsum (-q11EdgeS001G035082F02AtanDown ^ 2) 0 6 = q11EdgeS001G035082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge8 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (-220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G035082F02AtanH0 = N3.frac (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe4b1239613e7c19
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G035082F02AtanH1 = N3.frac (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a1933cfb1861dfd4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-220563260470425309649 : Int) * (9632755221020593611402736332869148138330494161319966393492394966885068632357197000588698106748667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2124631898861814511687794881947987883448976499204672292577257168328696463699962367283316513355946336331441730092987883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH1) = N3.frac (-2124631898861814511687794881947987883448976499204672292577257168328696463699962367283316513355946336331441730092987883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2124631898861814511687794881947987883448976499204672292577257168328696463699962367283316513355946336331441730092987883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH1)) = N3.frac (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G035082F02AtanDown ^ 2)) * q11EdgeS001G035082F02AtanH1)) = q11EdgeS001G035082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G035082F02AtanDown ^ 2) 0 5 q11EdgeS001G035082F02AtanH1 q11EdgeS001G035082F02AtanH0 q11EdgeS001G035082F02AtanH1_exact hBridge33
theorem q11EdgeS001G035082F02AtanP0_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G035082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G035082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b32d979c38edddd0 : q11EdgeS001G035082F02AtanP1 = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP1_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G035082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP1 = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b32d979c38edddd0
  have hBridge2 : q11EdgeS001G035082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP0 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220563260470425309649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (220563260470425309649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP0 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 0 q11EdgeS001G035082F02AtanP0 q11EdgeS001G035082F02AtanP1 q11EdgeS001G035082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58cf61254aca3ff9 : q11EdgeS001G035082F02AtanP2 = N3.frac (48648151869344679986685763438357532503201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP2_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G035082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP2 = N3.frac (48648151869344679986685763438357532503201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58cf61254aca3ff9
  have hBridge2 : q11EdgeS001G035082F02AtanP1 = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_b32d979c38edddd0
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220563260470425309649 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (48648151869344679986685763438357532503201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP1 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (48648151869344679986685763438357532503201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48648151869344679986685763438357532503201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (48648151869344679986685763438357532503201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP1 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 1 q11EdgeS001G035082F02AtanP1 q11EdgeS001G035082F02AtanP2 q11EdgeS001G035082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_29a21dc31faa18e7 : q11EdgeS001G035082F02AtanP3 = N3.frac (10729994992163078588508217853000409877211278147049912508686449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP3_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G035082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP3 = N3.frac (10729994992163078588508217853000409877211278147049912508686449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29a21dc31faa18e7
  have hBridge2 : q11EdgeS001G035082F02AtanP2 = N3.frac (48648151869344679986685763438357532503201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_58cf61254aca3ff9
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48648151869344679986685763438357532503201 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (10729994992163078588508217853000409877211278147049912508686449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP2 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (10729994992163078588508217853000409877211278147049912508686449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10729994992163078588508217853000409877211278147049912508686449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (10729994992163078588508217853000409877211278147049912508686449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP2 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 2 q11EdgeS001G035082F02AtanP2 q11EdgeS001G035082F02AtanP3 q11EdgeS001G035082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9b0da8248e984531 : q11EdgeS001G035082F02AtanP4 = N3.frac (2366642680302824281838106639752071420332786997091121676551683557020921173075246401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP4_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G035082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP4 = N3.frac (2366642680302824281838106639752071420332786997091121676551683557020921173075246401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b0da8248e984531
  have hBridge2 : q11EdgeS001G035082F02AtanP3 = N3.frac (10729994992163078588508217853000409877211278147049912508686449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_29a21dc31faa18e7
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10729994992163078588508217853000409877211278147049912508686449 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (2366642680302824281838106639752071420332786997091121676551683557020921173075246401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP3 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (2366642680302824281838106639752071420332786997091121676551683557020921173075246401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2366642680302824281838106639752071420332786997091121676551683557020921173075246401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (2366642680302824281838106639752071420332786997091121676551683557020921173075246401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP3 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 3 q11EdgeS001G035082F02AtanP3 q11EdgeS001G035082F02AtanP4 q11EdgeS001G035082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_09db0132c38a378a : q11EdgeS001G035082F02AtanP5 = N3.frac (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP5_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G035082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP5 = N3.frac (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09db0132c38a378a
  have hBridge2 : q11EdgeS001G035082F02AtanP4 = N3.frac (2366642680302824281838106639752071420332786997091121676551683557020921173075246401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b0da8248e984531
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2366642680302824281838106639752071420332786997091121676551683557020921173075246401 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP4 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP4 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 4 q11EdgeS001G035082F02AtanP4 q11EdgeS001G035082F02AtanP5 q11EdgeS001G035082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b5e78d4642656c3d : q11EdgeS001G035082F02AtanP6 = N3.frac (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanP6_exact : (q11EdgeS001G035082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G035082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G035082F02AtanP6 = N3.frac (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5e78d4642656c3d
  have hBridge2 : q11EdgeS001G035082F02AtanP5 = N3.frac (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_09db0132c38a378a
  have hBridge3 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14851372343 : Int) * (14851372343 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (220563260470425309649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G035082F02AtanDown ^ 2) = (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanDown) := pow_two q11EdgeS001G035082F02AtanDown
  have hBridge10 : (q11EdgeS001G035082F02AtanDown ^ 2) = N3.frac (220563260470425309649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (521994425936057326519367018564289827114680875463242871770656660785492022000329162322970369767397823249 : Int) * (220563260470425309649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G035082F02AtanP5 * (q11EdgeS001G035082F02AtanDown ^ 2)) = N3.frac (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G035082F02AtanP5 * (q11EdgeS001G035082F02AtanDown ^ 2)) = q11EdgeS001G035082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G035082F02AtanDown ^ 2) 5 q11EdgeS001G035082F02AtanP5 q11EdgeS001G035082F02AtanP6 q11EdgeS001G035082F02AtanP5_exact hBridge19
def q11EdgeS001G035082F02AtanSeries : QI := ⟨((509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Rat) / (45045 * 2 ^ 507)), ((509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G035082F02AtanShifted : QI := ⟨((509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Rat) / (45045 * 2 ^ 507)), ((509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G035082F02AtanPositive : QI := ⟨((555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G035082F02AtanValue : QI := ⟨((1697413303845 : Rat) / 1099511627776), ((1697413303847 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d3a320de0ce6556 : q11EdgeS001G035082F02AtanSeries.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7e04221b2365b36 : q11EdgeS001G035082F02AtanSeries.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanSeries_exact : atser q11EdgeS001G035082F02AtanRatio = q11EdgeS001G035082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G035082F02AtanRatio q11EdgeS001G035082F02AtanDown q11EdgeS001G035082F02AtanUp q11EdgeS001G035082F02AtanH0 q11EdgeS001G035082F02AtanP6 q11EdgeS001G035082F02AtanSeries
    q11EdgeS001G035082F02AtanDown_exact q11EdgeS001G035082F02AtanUp_exact q11EdgeS001G035082F02AtanH0_exact q11EdgeS001G035082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02AtanDown = N3.frac (14851372343) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G035082F02AtanUp = N3.frac (29702744687) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G035082F02AtanH0 = N3.frac (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe4b1239613e7c19
  have hBridge7 : q11EdgeS001G035082F02AtanP6 = N3.frac (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b5e78d4642656c3d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (14851372343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14851372343 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G035082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14851372343 : Int) * (8735664262213577895603312137725899809531034004119212780791636288157202563583521462819944368169922946168946381400346528277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (129736602621572230717839171181418635346058166208968624767581028815653056589053009623471024578237403167174568094179036040669105243011 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) = N3.frac (129736602621572230717839171181418635346058166208968624767581028815653056589053009623471024578237403167174568094179036040669105243011) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14851372343 : Int) * (115132792531844744940017807253108612956834381086031285043112439713965441638463761131347484205010825955983380846879396229601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) = N3.frac (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat)) = N3.frac (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((129736602621572230717839171181418635346058166208968624767581028815653056589053009623471024578237403167174568094179036040669105243011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) - ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat))) = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((129736602621572230717839171181418635346058166208968624767581028815653056589053009623471024578237403167174568094179036040669105243011 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1709879970779795991772069656566322055242221580092607330322029649807241190807261307073852417244927122618278117676980583020834769325143 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (509736268139480385537702099354866089847988688881187113942492906126151707803527760442547703581932423743307541881337630025358403127309493056577457843469862287 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) + ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat))) = N3.frac (509736268139480385537702099354866089847988688881187113942492906126151707803527760442547703581932423743307541881337630025358403127309493056577457843469862287) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29702744687 : Int) * 549755813888 - (14851372343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G035082F02AtanUp - q11EdgeS001G035082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((509736268139480385537702099354866089847988688881187113942492906126151707803527760442547703581932423743307541881337630025358403127309493056577457843469862287 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) + ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F02AtanUp - q11EdgeS001G035082F02AtanDown)) = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G035082F02AtanSeries.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d3a320de0ce6556
  have hBridge52 : q11EdgeS001G035082F02AtanSeries.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e04221b2365b36
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) - ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat))) = q11EdgeS001G035082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanH0) + ((q11EdgeS001G035082F02AtanDown * q11EdgeS001G035082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G035082F02AtanUp - q11EdgeS001G035082F02AtanDown)) = q11EdgeS001G035082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6bc3b6c94f1ebe17 : q11EdgeS001G035082F02AtanShifted.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6fc81be3326a51c : q11EdgeS001G035082F02AtanShifted.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanShifted_exact : atanS q11EdgeS001G035082F02AtanReduced = q11EdgeS001G035082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G035082F02AtanReduced q11EdgeS001G035082F02AtanRatio q11EdgeS001G035082F02AtanIndex q11EdgeS001G035082F02AtanSeries q11EdgeS001G035082F02AtanShifted
    q11EdgeS001G035082F02AtanIndex_exact q11EdgeS001G035082F02AtanRatio_exact q11EdgeS001G035082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02AtanSeries.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d3a320de0ce6556
  have hBridge5 : q11EdgeS001G035082F02AtanSeries.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d7e04221b2365b36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G035082F02AtanSeries.lo) = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G035082F02AtanSeries.hi) = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G035082F02AtanShifted.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bc3b6c94f1ebe17
  have hBridge17 : q11EdgeS001G035082F02AtanShifted.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6fc81be3326a51c
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G035082F02AtanSeries.lo) = q11EdgeS001G035082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G035082F02AtanSeries.hi) = q11EdgeS001G035082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G035082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b5e7585d6dc6f55a : q11EdgeS001G035082F02AtanPositive.lo = N3.frac (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6ac78eea7d83d3c : q11EdgeS001G035082F02AtanPositive.hi = N3.frac (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G035082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G035082F02AtanPositive_exact : atanP q11EdgeS001G035082F02AtanMagnitude = q11EdgeS001G035082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G035082F02AtanMagnitude q11EdgeS001G035082F02AtanReduced q11EdgeS001G035082F02AtanShifted q11EdgeS001G035082F02AtanPositive
    q11EdgeS001G035082F02AtanReduced_exact q11EdgeS001G035082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02AtanMagnitude = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (1 : Int) * 663786144050000000000 < (24571486286814438958829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23907700142764438958828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G035082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G035082F02AtanShifted.lo = N3.frac (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6bc3b6c94f1ebe17
  have hBridge24 : q11EdgeS001G035082F02AtanShifted.hi = N3.frac (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6fc81be3326a51c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (509736268156645810763408138180865119049164613715470024506011415097153993600198276796934464123719434047567184928321810214855932586333596335932138118326044047 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F02AtanShifted.hi) = N3.frac (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (509736268139480385525852631157362103625008246161182502099664310576109939004396094969383522129638102885285744629830285065613735771808017616243072892046621297 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F02AtanShifted.lo) = N3.frac (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G035082F02AtanPositive.lo = N3.frac (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e7585d6dc6f55a
  have hBridge46 : q11EdgeS001G035082F02AtanPositive.hi = N3.frac (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ac78eea7d83d3c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G035082F02AtanShifted.hi) = q11EdgeS001G035082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G035082F02AtanShifted.lo) = q11EdgeS001G035082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G035082F02AtanValue_exact : atanI q11EdgeS001G035082F02AtanArgument = q11EdgeS001G035082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G035082F02AtanArgument q11EdgeS001G035082F02AtanMagnitude q11EdgeS001G035082F02AtanPositive q11EdgeS001G035082F02AtanValue
    q11EdgeS001G035082F02AtanMagnitude_exact q11EdgeS001G035082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02AtanArgument = N3.frac (24571486286814438958829) (663786144050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (663786144050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 663786144049999999999 rfl
  have hInt7 : (0 : Int) * 663786144050000000000 ≤ (24571486286814438958829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24571486286814438958829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G035082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G035082F02AtanPositive.lo = N3.frac (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b5e7585d6dc6f55a
  have hBridge10 : q11EdgeS001G035082F02AtanPositive.hi = N3.frac (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6ac78eea7d83d3c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1697413303845 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 58679847973226363878106438816918081588018372948026518308166518796111438267229050214117430234013624070423206909313365923786357533605134092189664682404945742201263275114496 rfl
  have hInt13 : (555740759740310483161964258298622987858209789049480361358458518277049941325306317110864279726641395108325560614565470707516431106607885089591230201993962945111478753226221 : Int) * 1099511627776 < ((1697413303845 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 301305210456172343482108722056126849592642371593013162947387337834480228869119986223179692101973565282266467618337863076726804871447130385562248221070254257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G035082F02AtanPositive.lo) = N3.frac (1697413303845) 1099511627776 := root129_rdn_cert (1697413303845 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1697413303847 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 58679850200766511015158449484579113265026178122314230265491703865988225092683018079880293948743379253363932624792651281459893361892318465123503380449087210190240871350271 rfl
  have hInt17 : (555740759740637887667349150384278568572748222328254451416704563098560453883267935382122076280899215485105121793462118178275130120392335286711888841363726196783380407587347 : Int) * 1099511627776 ≤ (1697413303847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 301305208228632196345056711388465817915634566418725450990062152764603442043666018357416828387243810099325741902858577719053269043159946012628409523026112789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G035082F02AtanPositive.hi) = N3.frac (1697413303847) 1099511627776 := root129_rup_cert (1697413303847 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G035082F02AtanValue.lo = N3.frac (1697413303845) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G035082F02AtanValue.hi = N3.frac (1697413303847) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1697413303845 : Int) * 1099511627776 = (1697413303845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G035082F02AtanPositive.lo) = q11EdgeS001G035082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1697413303847 : Int) * 1099511627776 = (1697413303847 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G035082F02AtanPositive.hi) = q11EdgeS001G035082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G035082F02 : EV := ⟨⟨((3397341162623 : Rat) / 1099511627776), ((3397341162741 : Rat) / 1099511627776)⟩, ⟨((1747298069117 : Rat) / 1099511627776), ((1747298069141 : Rat) / 1099511627776)⟩, ⟨((1697413303845 : Rat) / 1099511627776), ((1697413303847 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G035082F02AtU_exact : edge q11EdgeS001G035082F02U q11EdgeS001G035082Y = q11EdgeS001G035082F02 := by
  refine q11Edge082_exact q11EdgeS001G035082F02U q11EdgeS001G035082Y q11EdgeS001G035082F02LogArgument q11EdgeS001G035082F02AtanArgument q11EdgeS001G035082F02LogValue q11EdgeS001G035082F02AtanValue q11EdgeS001G035082F02
    q11EdgeS001G035082F02LogArgument_exact q11EdgeS001G035082F02AtanArgument_exact q11EdgeS001G035082F02LogValue_exact q11EdgeS001G035082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G035082F02U = N3.frac (24571486286814438958829) (5016804105376814605000) := rfl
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
  have hInt18 : (0 : Int) * 5016804105376814605000 ≤ (24571486286814438958829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24571486286814438958829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G035082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003360821075362921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003360821075362920 rfl
  have hInt22 : (0 : Int) * 1003360821075362921 ≤ (132757228810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132757228810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G035082F02LogValue.lo = N3.frac (1747298069117) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G035082F02LogValue.hi = N3.frac (1747298069141) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1747298069117 : Int) * (1099511627776 : Int) = (1747298069117 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) = N3.frac (1747298069117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747298069141 : Int) * (1099511627776 : Int) = (1747298069141 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) = N3.frac (1747298069141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G035082F02AtanValue.lo = N3.frac (1697413303845) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G035082F02AtanValue.hi = N3.frac (1697413303847) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1747298069117 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647786441341 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) - (1 : Rat)) = N3.frac (647786441341) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (24571486286814438958829 : Int) * (647786441341 : Int) * (5516034448136180860193320468480000 : Int) = (15917075660194707464355307122549689 : Int) * 5016804105376814605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) - (1 : Rat))) = N3.frac (15917075660194707464355307122549689) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (132757228810000000 : Int) * (1697413303845 : Int) * (8618803825212782594052063232 : Int) = (1760499112216318107612890625 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.lo) = N3.frac (1760499112216318107612890625) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5516034448136180860193320468480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((15917075660194707464355307122549689 : Int) * 8618803825212782594052063232 + (1760499112216318107612890625 : Int) * 5516034448136180860193320468480000) * (5516034448136180860193320468480000 : Int) = (17043795092013151053227557122549689 : Int) * 5516034448136180860193320468480000 * 8618803825212782594052063232 := rfl
  have hBridge57 : ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.lo)) = N3.frac (17043795092013151053227557122549689) (5516034448136180860193320468480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747298069141 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (647786441365 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) - (1 : Rat)) = N3.frac (647786441365) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5016804105376814605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (24571486286814438958829 : Int) * (647786441365 : Int) * (1103206889627236172038664093696000 : Int) = (3183415132156884627047770731512317 : Int) * 5016804105376814605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) - (1 : Rat))) = N3.frac (3183415132156884627047770731512317) (1103206889627236172038664093696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003360821075362921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (132757228810000000 : Int) * (1697413303847 : Int) * (8618803825212782594052063232 : Int) = (1760499112218392439313046875 : Int) * 1003360821075362921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.hi) = N3.frac (1760499112218392439313046875) (8618803825212782594052063232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8618803825212782594052063232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1103206889627236172038664093696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3183415132156884627047770731512317 : Int) * 8618803825212782594052063232 + (1760499112218392439313046875 : Int) * 1103206889627236172038664093696000) * (1103206889627236172038664093696000 : Int) = (3408759018520838859279840731512317 : Int) * 1103206889627236172038664093696000 * 8618803825212782594052063232 := rfl
  have hBridge77 : ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.hi)) = N3.frac (3408759018520838859279840731512317) (1103206889627236172038664093696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5516034448136180860193320468480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3397341162623 : Int) * 5516034448136180860193320468480000 ≤ (17043795092013151053227557122549689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488532333024569429965042209521664 rfl
  have hInt80 : (17043795092013151053227557122549689 : Int) * 1099511627776 < ((3397341162623 : Int)+1) * 5516034448136180860193320468480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5027502115111611430228278258958335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.lo))) = N3.frac (3397341162623) 1099511627776 := root129_rdn_cert (3397341162623 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1103206889627236172038664093696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3397341162741 : Int)-1) * 1103206889627236172038664093696000 < (3408759018520838859279840731512317 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994284057350937493677298776276991 rfl
  have hInt84 : (3408759018520838859279840731512317 : Int) * 1099511627776 ≤ (3397341162741 : Int) * 1103206889627236172038664093696000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108922832276298678361365317419008 rfl
  have hBridge85 : (rup ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.hi))) = N3.frac (3397341162741) 1099511627776 := root129_rup_cert (3397341162741 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G035082F02.g.lo = N3.frac (3397341162623) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3397341162623 : Int) * 1099511627776 = (3397341162623 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.lo))) = q11EdgeS001G035082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G035082F02.g.hi = N3.frac (3397341162741) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3397341162741 : Int) * 1099511627776 = (3397341162741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G035082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G035082Y * q11EdgeS001G035082F02AtanValue.hi))) = q11EdgeS001G035082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G035082F02.l.lo = N3.frac (1747298069117) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1747298069117 : Int) * 1099511627776 = (1747298069117 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.lo) = q11EdgeS001G035082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G035082F02.l.hi = N3.frac (1747298069141) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747298069141 : Int) * 1099511627776 = (1747298069141 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G035082F02LogValue.hi) = q11EdgeS001G035082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G035082F02.a.lo = N3.frac (1697413303845) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1697413303845 : Int) * 1099511627776 = (1697413303845 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G035082F02AtanValue.lo = q11EdgeS001G035082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G035082F02.a.hi = N3.frac (1697413303847) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1697413303847 : Int) * 1099511627776 = (1697413303847 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G035082F02AtanValue.hi = q11EdgeS001G035082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G035082F02_exact : edge (q11EdgeS001G035082X + frequencyEdge 2) q11EdgeS001G035082Y = q11EdgeS001G035082F02 := by
  rw [q11EdgeS001G035082F02U_exact]
  exact q11EdgeS001G035082F02AtU_exact

end Li2Lean.P0.Q11Data
end
