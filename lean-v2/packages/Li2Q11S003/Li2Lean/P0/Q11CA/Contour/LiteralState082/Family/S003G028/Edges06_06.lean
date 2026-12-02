/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G028.Coordinates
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
def q11EdgeS003G028082P06U : Rat := ((274099235364281622441 : Rat) / 206243057412379045000)
def q11EdgeS003G028082P06LogArgument : Rat := ((81678234302535243180874965718247274798481 : Rat) / 42536198730805878937137606755112025000000)
def q11EdgeS003G028082P06AtanArgument : Rat := ((274099235364281622441 : Rat) / 80918746130000000000)
theorem q11EdgeS003G028082P06U_exact : q11EdgeS003G028082X - pinnedEdge 6 = q11EdgeS003G028082P06U := by
  have hBridge1 : q11EdgeS003G028082X = N3.frac (480342292776660667441) (206243057412379045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((480342292776660667441 : Int) * 32 - (32 : Int) * 206243057412379045000) * (206243057412379045000 : Int) = (274099235364281622441 : Int) * 206243057412379045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G028082X - pinnedEdge 6) = N3.frac (274099235364281622441) (206243057412379045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G028082P06U = N3.frac (274099235364281622441) (206243057412379045000) := rfl
  have hInt9 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274099235364281622441 : Int) * 206243057412379045000 = (274099235364281622441 : Int) * 206243057412379045000 := rfl
  have hBridge12 : (q11EdgeS003G028082X - pinnedEdge 6) = q11EdgeS003G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G028082P06LogArgument_exact : q11EdgeS003G028082P06U ^ 2 + q11EdgeS003G028082Y ^ 2 = q11EdgeS003G028082P06LogArgument := by
  have hBridge1 : q11EdgeS003G028082P06U = N3.frac (274099235364281622441) (206243057412379045000) := rfl
  have hInt2 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274099235364281622441 : Int) * (274099235364281622441 : Int) * (42536198730805878937137606755112025000000 : Int) = (75130390827283853203974965718247274798481 : Int) * 206243057412379045000 * 206243057412379045000 := rfl
  have hBridge6 : (q11EdgeS003G028082P06U * q11EdgeS003G028082P06U) = N3.frac (75130390827283853203974965718247274798481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06U ^ 2) = (q11EdgeS003G028082P06U * q11EdgeS003G028082P06U) := pow_two q11EdgeS003G028082P06U
  have hBridge8 : (q11EdgeS003G028082P06U ^ 2) = N3.frac (75130390827283853203974965718247274798481) (42536198730805878937137606755112025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt10 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16183749226000000 : Int) * (16183749226000000 : Int) * (1701447949232235157485504270204481 : Int) = (261913739010055599076000000000000 : Int) * 41248611482475809 * 41248611482475809 := rfl
  have hBridge14 : (q11EdgeS003G028082Y * q11EdgeS003G028082Y) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G028082Y ^ 2) = (q11EdgeS003G028082Y * q11EdgeS003G028082Y) := pow_two q11EdgeS003G028082Y
  have hBridge16 : (q11EdgeS003G028082Y ^ 2) = N3.frac (261913739010055599076000000000000) (1701447949232235157485504270204481) := hBridge15.trans hBridge14
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1701447949232235157485504270204481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75130390827283853203974965718247274798481 : Int) * 1701447949232235157485504270204481 + (261913739010055599076000000000000 : Int) * 42536198730805878937137606755112025000000) * (42536198730805878937137606755112025000000 : Int) = (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 * 1701447949232235157485504270204481 := rfl
  have hBridge21 : ((q11EdgeS003G028082P06U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G028082P06LogArgument = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := rfl
  have hInt23 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 = (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 := rfl
  have hBridge26 : ((q11EdgeS003G028082P06U ^ 2) + (q11EdgeS003G028082Y ^ 2)) = q11EdgeS003G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G028082P06AtanArgument_exact : q11EdgeS003G028082P06U / q11EdgeS003G028082Y = q11EdgeS003G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G028082P06U = N3.frac (274099235364281622441) (206243057412379045000) := rfl
  have hBridge2 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
  have hInt3 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16183749226000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (274099235364281622441 : Int) * 41248611482475809 * (80918746130000000000 : Int) = (274099235364281622441 : Int) * 206243057412379045000 * (16183749226000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G028082P06U / q11EdgeS003G028082Y) = N3.frac (274099235364281622441) (80918746130000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G028082P06AtanArgument = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hInt10 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (274099235364281622441 : Int) * 80918746130000000000 = (274099235364281622441 : Int) * 80918746130000000000 := rfl
  have hBridge13 : (q11EdgeS003G028082P06U / q11EdgeS003G028082Y) = q11EdgeS003G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G028082P06LogK : Int := 1
def q11EdgeS003G028082P06LogDown : Rat := ((131955503535 : Rat) / 137438953472)
def q11EdgeS003G028082P06LogUp : Rat := ((1055644028281 : Rat) / 1099511627776)
def q11EdgeS003G028082P06LogY : Rat := ((-5483449937 : Rat) / 269394457007)
theorem q11EdgeS003G028082P06LogK_exact : logRed q11EdgeS003G028082P06LogArgument = q11EdgeS003G028082P06LogK := by
  have hBridge1 : q11EdgeS003G028082P06LogArgument = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := rfl
  have hInt2 : (42536198730805878937137606755112025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-19394497776862831797905817914082392320079 : Int) * 81678234302535243180874965718247274798481 + (37241417448319063485703686709725290876991 : Int) * 42536198730805878937137606755112025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G028082P06LogArgument.num = (81678234302535243180874965718247274798481 : Int) ∧ q11EdgeS003G028082P06LogArgument.den = (42536198730805878937137606755112025000000 : Nat) := N3.canonical hInt2 (-19394497776862831797905817914082392320079) (37241417448319063485703686709725290876991) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 81678234302535243180874965718247274798481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (81678234302535243180874965718247274798481 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 81678234302535243180874965718247274798481 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 42536198730805878937137606755112025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (42536198730805878937137606755112025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 42536198730805878937137606755112025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (81678234302535243180874965718247274798481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G028082P06LogArgument / pow2z (1 : Int)) = N3.frac (81678234302535243180874965718247274798481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (85072397461611757874275213510224050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85072397461611757874275213510224049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (81678234302535243180874965718247274798481 : Int) * 3 ≤ (4 : Int) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95254886938841301954475956886154375604557 rfl
  have hBridge42 : (q11EdgeS003G028082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (85072397461611757874275213510224050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85072397461611757874275213510224049999999 rfl
  have hInt45 : (2 : Int) * 85072397461611757874275213510224050000000 ≤ (81678234302535243180874965718247274798481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74889907984382213794074470134293724395443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G028082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G028082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 81678234302535243180874965718247274798481 : Int) - (Nat.log2 42536198730805878937137606755112025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G028082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G028082P06LogDown_exact : rdn (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK) = q11EdgeS003G028082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogArgument = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81678234302535243180874965718247274798481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK) = N3.frac (81678234302535243180874965718247274798481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85072397461611757874275213510224050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1055644028280 : Int) * 85072397461611757874275213510224050000000 ≤ (81678234302535243180874965718247274798481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36962529599941373508262992017692682208256 rfl
  have hInt18 : (81678234302535243180874965718247274798481 : Int) * 1099511627776 < ((1055644028280 : Int)+1) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48109867861670384366012221492531367791743 rfl
  have hBridge19 : (rdn (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK)) = N3.frac (1055644028280) 1099511627776 := root129_rdn_cert (1055644028280 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P06LogDown = N3.frac (131955503535) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055644028280 : Int) * 137438953472 = (131955503535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK)) = q11EdgeS003G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P06LogUp_exact : rup (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK) = q11EdgeS003G028082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogArgument = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := rfl
  have hInt10 : (42536198730805878937137606755112025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (85072397461611757874275213510224050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81678234302535243180874965718247274798481 : Int) * 1 * (85072397461611757874275213510224050000000 : Int) = (81678234302535243180874965718247274798481 : Int) * 42536198730805878937137606755112025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK) = N3.frac (81678234302535243180874965718247274798481) (85072397461611757874275213510224050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (85072397461611757874275213510224050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1055644028281 : Int)-1) * 85072397461611757874275213510224050000000 < (81678234302535243180874965718247274798481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36962529599941373508262992017692682208255 rfl
  have hInt18 : (81678234302535243180874965718247274798481 : Int) * 1099511627776 ≤ (1055644028281 : Int) * 85072397461611757874275213510224050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48109867861670384366012221492531367791744 rfl
  have hBridge19 : (rup (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK)) = N3.frac (1055644028281) 1099511627776 := root129_rup_cert (1055644028281 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G028082P06LogUp = N3.frac (1055644028281) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1055644028281 : Int) * 1099511627776 = (1055644028281 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G028082P06LogArgument / pow2z q11EdgeS003G028082P06LogK)) = q11EdgeS003G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G028082P06LogY_exact : logCoordinate q11EdgeS003G028082P06LogDown = q11EdgeS003G028082P06LogY := by
  have hBridge1 : q11EdgeS003G028082P06LogDown = N3.frac (131955503535) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((131955503535 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-5483449937 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G028082P06LogDown - (1 : Rat)) = N3.frac (-5483449937) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((131955503535 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (269394457007 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G028082P06LogDown + (1 : Rat)) = N3.frac (269394457007) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-5483449937 : Int) * 137438953472 * (269394457007 : Int) = (-5483449937 : Int) * 137438953472 * (269394457007 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G028082P06LogDown - (1 : Rat)) / (q11EdgeS003G028082P06LogDown + (1 : Rat))) = N3.frac (-5483449937) (269394457007) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G028082P06LogDown = ((q11EdgeS003G028082P06LogDown - (1 : Rat)) / (q11EdgeS003G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G028082P06LogDown = N3.frac (-5483449937) (269394457007) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt23 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-5483449937 : Int) * 269394457007 = (-5483449937 : Int) * 269394457007 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G028082P06LogDown = q11EdgeS003G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G028082P06LogH0 : Rat := ((996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716 : Rat) / 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255)
def q11EdgeS003G028082P06LogH1 : Rat := ((4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469 : Rat) / 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495)
def q11EdgeS003G028082P06LogH2 : Rat := ((37852596474279219157828601896255158947035530324765144163161039496909216 : Rat) / 189206970571959851606850114234028884927033970138088665627332821116266255)
def q11EdgeS003G028082P06LogH3 : Rat := ((521590641781107468617924442031545226038519119279 : Rat) / 3649957913620904087719516596584546733729097435893)
def q11EdgeS003G028082P06LogH4 : Rat := ((798577722135964353114260 : Rat) / 7184763973143540768406851)
def q11EdgeS003G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P06LogP1 : Rat := ((30068223211585303969 : Rat) / 72573373466096371398049)
def q11EdgeS003G028082P06LogP2 : Rat := ((904098047101717251293695029654127152961 : Rat) / 5266894536249500848080110528982029918801006401)
def q11EdgeS003G028082P06LogP3 : Rat := ((27184621885412798108641984722499529448139420897629743402209 : Rat) / 382236304185777477993636594412179565509159535632502354802692567911649)
def q11EdgeS003G028082P06LogP4 : Rat := ((817393278773138945492022198658551592147240094384837488167018993978863491067521 : Rat) / 27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801)
def q11EdgeS003G028082P06LogP5 : Rat := ((24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849 : Rat) / 2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249)
def q11EdgeS003G028082P06LogP6 : Rat := ((739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681 : Rat) / 146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201)
theorem q11EdgeS003G028082P06LogH6_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 6 0 = q11EdgeS003G028082P06LogH6 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G028082P06LogH5_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 5 1 = q11EdgeS003G028082P06LogH5 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 72573373466096371398049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH6)) = q11EdgeS003G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 5 0 q11EdgeS003G028082P06LogH6 q11EdgeS003G028082P06LogH5 q11EdgeS003G028082P06LogH6_exact hBridge32
theorem q11EdgeS003G028082P06LogH4_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 4 2 = q11EdgeS003G028082P06LogH4 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH4 = N3.frac (798577722135964353114260) (7184763973143540768406851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (798307108127060085378539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (1 : Int) * (798307108127060085378539 : Int) = (30068223211585303969 : Int) * 72573373466096371398049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH5) = N3.frac (30068223211585303969) (798307108127060085378539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (798307108127060085378539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7184763973143540768406851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 798307108127060085378539 + (30068223211585303969 : Int) * 9) * (7184763973143540768406851 : Int) = (798577722135964353114260 : Int) * 9 * 798307108127060085378539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH5)) = N3.frac (798577722135964353114260) (7184763973143540768406851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7184763973143540768406851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7184763973143540768406851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (798577722135964353114260 : Int) * 7184763973143540768406851 = (798577722135964353114260 : Int) * 7184763973143540768406851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH5)) = q11EdgeS003G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 4 1 q11EdgeS003G028082P06LogH5 q11EdgeS003G028082P06LogH4 q11EdgeS003G028082P06LogH5_exact hBridge32
theorem q11EdgeS003G028082P06LogH3_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 3 3 = q11EdgeS003G028082P06LogH3 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH3 = N3.frac (521590641781107468617924442031545226038519119279) (3649957913620904087719516596584546733729097435893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH4 = N3.frac (798577722135964353114260) (7184763973143540768406851) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7184763973143540768406851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (521422559088700583959930942369220961961299633699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (798577722135964353114260 : Int) * (521422559088700583959930942369220961961299633699 : Int) = (24011813200983522570499951760609153888497940 : Int) * 72573373466096371398049 * 7184763973143540768406851 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH4) = N3.frac (24011813200983522570499951760609153888497940) (521422559088700583959930942369220961961299633699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (521422559088700583959930942369220961961299633699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3649957913620904087719516596584546733729097435893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 521422559088700583959930942369220961961299633699 + (24011813200983522570499951760609153888497940 : Int) * 7) * (3649957913620904087719516596584546733729097435893 : Int) = (521590641781107468617924442031545226038519119279 : Int) * 7 * 521422559088700583959930942369220961961299633699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH4)) = N3.frac (521590641781107468617924442031545226038519119279) (3649957913620904087719516596584546733729097435893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3649957913620904087719516596584546733729097435893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3649957913620904087719516596584546733729097435893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (521590641781107468617924442031545226038519119279 : Int) * 3649957913620904087719516596584546733729097435893 = (521590641781107468617924442031545226038519119279 : Int) * 3649957913620904087719516596584546733729097435893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH4)) = q11EdgeS003G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 3 2 q11EdgeS003G028082P06LogH4 q11EdgeS003G028082P06LogH3 q11EdgeS003G028082P06LogH4_exact hBridge32
theorem q11EdgeS003G028082P06LogH2_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 2 4 = q11EdgeS003G028082P06LogH2 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH2 = N3.frac (37852596474279219157828601896255158947035530324765144163161039496909216) (189206970571959851606850114234028884927033970138088665627332821116266255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH3 = N3.frac (521590641781107468617924442031545226038519119279) (3649957913620904087719516596584546733729097435893) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3649957913620904087719516596584546733729097435893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37841394114391970321370022846805776985406794027617733125466564223253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (521590641781107468617924442031545226038519119279 : Int) * (37841394114391970321370022846805776985406794027617733125466564223253251 : Int) = (2240471977449767291715809889876392325747259429482207538895054731193 : Int) * 72573373466096371398049 * 3649957913620904087719516596584546733729097435893 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH3) = N3.frac (2240471977449767291715809889876392325747259429482207538895054731193) (37841394114391970321370022846805776985406794027617733125466564223253251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37841394114391970321370022846805776985406794027617733125466564223253251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (189206970571959851606850114234028884927033970138088665627332821116266255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37841394114391970321370022846805776985406794027617733125466564223253251 + (2240471977449767291715809889876392325747259429482207538895054731193 : Int) * 5) * (189206970571959851606850114234028884927033970138088665627332821116266255 : Int) = (37852596474279219157828601896255158947035530324765144163161039496909216 : Int) * 5 * 37841394114391970321370022846805776985406794027617733125466564223253251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH3)) = N3.frac (37852596474279219157828601896255158947035530324765144163161039496909216) (189206970571959851606850114234028884927033970138088665627332821116266255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (189206970571959851606850114234028884927033970138088665627332821116266255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (189206970571959851606850114234028884927033970138088665627332821116266255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (37852596474279219157828601896255158947035530324765144163161039496909216 : Int) * 189206970571959851606850114234028884927033970138088665627332821116266255 = (37852596474279219157828601896255158947035530324765144163161039496909216 : Int) * 189206970571959851606850114234028884927033970138088665627332821116266255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH3)) = q11EdgeS003G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 2 3 q11EdgeS003G028082P06LogH3 q11EdgeS003G028082P06LogH2 q11EdgeS003G028082P06LogH3_exact hBridge32
theorem q11EdgeS003G028082P06LogH1_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 1 5 = q11EdgeS003G028082P06LogH1 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH1 = N3.frac (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469) (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH2 = N3.frac (37852596474279219157828601896255158947035530324765144163161039496909216) (189206970571959851606850114234028884927033970138088665627332821116266255) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (189206970571959851606850114234028884927033970138088665627332821116266255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (37852596474279219157828601896255158947035530324765144163161039496909216 : Int) * (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) = (1138160319926694456929728873283955902341347123321223432533624836803408791294719303357478304 : Int) * 72573373466096371398049 * 189206970571959851606850114234028884927033970138088665627332821116266255 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH2) = N3.frac (1138160319926694456929728873283955902341347123321223432533624836803408791294719303357478304) (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 + (1138160319926694456929728873283955902341347123321223432533624836803408791294719303357478304 : Int) * 3) * (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) = (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469 : Int) * 3 * 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH2)) = N3.frac (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469) (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469 : Int) * 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 = (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469 : Int) * 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH2)) = q11EdgeS003G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 1 4 q11EdgeS003G028082P06LogH2 q11EdgeS003G028082P06LogH1 q11EdgeS003G028082P06LogH2_exact hBridge32
theorem q11EdgeS003G028082P06LogH0_exact : hsum (q11EdgeS003G028082P06LogY ^ 2) 0 6 = q11EdgeS003G028082P06LogH0 := by
  have hBridge1 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt2 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge6 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge8 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G028082P06LogH0 = N3.frac (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716) (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G028082P06LogH1 = N3.frac (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469) (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495) := rfl
  have hInt19 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30068223211585303969 : Int) * (4578267539555776053955766167622681127987375744760143599782915133717266371193357265226447990469 : Int) * (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) = (137660370301718524336716616869856285470947147642207769419988186386843565179940728422187065911876318268552579871461 : Int) * 72573373466096371398049 * 13731388137707548078496509316248191516255103192910467129051144526641388887206187637769271536495 := rfl
  have hBridge23 : ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH1) = N3.frac (137660370301718524336716616869856285470947147642207769419988186386843565179940728422187065911876318268552579871461) (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 + (137660370301718524336716616869856285470947147642207769419988186386843565179940728422187065911876318268552579871461 : Int) * 1) * (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) = (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716 : Int) * 1 * 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH1)) = N3.frac (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716) (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716 : Int) * 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 = (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716 : Int) * 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G028082P06LogY ^ 2) * q11EdgeS003G028082P06LogH1)) = q11EdgeS003G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 0 5 q11EdgeS003G028082P06LogH1 q11EdgeS003G028082P06LogH0 q11EdgeS003G028082P06LogH1_exact hBridge32
theorem q11EdgeS003G028082P06LogP0_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P06LogP0 := by
  have hBridge1 : q11EdgeS003G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G028082P06LogP1_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P06LogP1 := by
  have hBridge1 : q11EdgeS003G028082P06LogP1 = N3.frac (30068223211585303969) (72573373466096371398049) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30068223211585303969 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 1 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP0 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30068223211585303969 : Int) * 72573373466096371398049 = (30068223211585303969 : Int) * 72573373466096371398049 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP0 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 0 q11EdgeS003G028082P06LogP0 q11EdgeS003G028082P06LogP1 q11EdgeS003G028082P06LogP0_exact hBridge19
theorem q11EdgeS003G028082P06LogP2_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P06LogP2 := by
  have hBridge1 : q11EdgeS003G028082P06LogP2 = N3.frac (904098047101717251293695029654127152961) (5266894536249500848080110528982029918801006401) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP1 = N3.frac (30068223211585303969) (72573373466096371398049) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5266894536249500848080110528982029918801006401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30068223211585303969 : Int) * (30068223211585303969 : Int) * (5266894536249500848080110528982029918801006401 : Int) = (904098047101717251293695029654127152961 : Int) * 72573373466096371398049 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP1 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (904098047101717251293695029654127152961) (5266894536249500848080110528982029918801006401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5266894536249500848080110528982029918801006401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5266894536249500848080110528982029918801006401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (904098047101717251293695029654127152961 : Int) * 5266894536249500848080110528982029918801006401 = (904098047101717251293695029654127152961 : Int) * 5266894536249500848080110528982029918801006401 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP1 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 1 q11EdgeS003G028082P06LogP1 q11EdgeS003G028082P06LogP2 q11EdgeS003G028082P06LogP1_exact hBridge19
theorem q11EdgeS003G028082P06LogP3_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P06LogP3 := by
  have hBridge1 : q11EdgeS003G028082P06LogP3 = N3.frac (27184621885412798108641984722499529448139420897629743402209) (382236304185777477993636594412179565509159535632502354802692567911649) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP2 = N3.frac (904098047101717251293695029654127152961) (5266894536249500848080110528982029918801006401) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (5266894536249500848080110528982029918801006401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (382236304185777477993636594412179565509159535632502354802692567911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (904098047101717251293695029654127152961 : Int) * (30068223211585303969 : Int) * (382236304185777477993636594412179565509159535632502354802692567911649 : Int) = (27184621885412798108641984722499529448139420897629743402209 : Int) * 5266894536249500848080110528982029918801006401 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP2 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (27184621885412798108641984722499529448139420897629743402209) (382236304185777477993636594412179565509159535632502354802692567911649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (382236304185777477993636594412179565509159535632502354802692567911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (382236304185777477993636594412179565509159535632502354802692567911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27184621885412798108641984722499529448139420897629743402209 : Int) * 382236304185777477993636594412179565509159535632502354802692567911649 = (27184621885412798108641984722499529448139420897629743402209 : Int) * 382236304185777477993636594412179565509159535632502354802692567911649 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP2 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 2 q11EdgeS003G028082P06LogP2 q11EdgeS003G028082P06LogP3 q11EdgeS003G028082P06LogP2_exact hBridge19
theorem q11EdgeS003G028082P06LogP4_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P06LogP4 := by
  have hBridge1 : q11EdgeS003G028082P06LogP4 = N3.frac (817393278773138945492022198658551592147240094384837488167018993978863491067521) (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP3 = N3.frac (27184621885412798108641984722499529448139420897629743402209) (382236304185777477993636594412179565509159535632502354802692567911649) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (382236304185777477993636594412179565509159535632502354802692567911649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27184621885412798108641984722499529448139420897629743402209 : Int) * (30068223211585303969 : Int) * (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 : Int) = (817393278773138945492022198658551592147240094384837488167018993978863491067521 : Int) * 382236304185777477993636594412179565509159535632502354802692567911649 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP3 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (817393278773138945492022198658551592147240094384837488167018993978863491067521) (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (817393278773138945492022198658551592147240094384837488167018993978863491067521 : Int) * 27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 = (817393278773138945492022198658551592147240094384837488167018993978863491067521 : Int) * 27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP3 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 3 q11EdgeS003G028082P06LogP3 q11EdgeS003G028082P06LogP4 q11EdgeS003G028082P06LogP3_exact hBridge19
theorem q11EdgeS003G028082P06LogP5_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P06LogP5 := by
  have hBridge1 : q11EdgeS003G028082P06LogP5 = N3.frac (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849) (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP4 = N3.frac (817393278773138945492022198658551592147240094384837488167018993978863491067521) (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (817393278773138945492022198658551592147240094384837488167018993978863491067521 : Int) * (30068223211585303969 : Int) * (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 : Int) = (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849 : Int) * 27740178055974844603023251143935740436878996349314075008184130356851290681224621490442972801 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP4 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849) (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849 : Int) * 2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 = (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849 : Int) * 2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP4 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 4 q11EdgeS003G028082P06LogP4 q11EdgeS003G028082P06LogP5 q11EdgeS003G028082P06LogP4_exact hBridge19
theorem q11EdgeS003G028082P06LogP6_exact : (q11EdgeS003G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P06LogP6 := by
  have hBridge1 : q11EdgeS003G028082P06LogP6 = N3.frac (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681) (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201) := rfl
  have hBridge2 : q11EdgeS003G028082P06LogP5 = N3.frac (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849) (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249) := rfl
  have hBridge3 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hInt4 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge8 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge10 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge9.trans hBridge8
  have hInt11 : (2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24577563557800313574471127364417269297353606658247050187805878354677279217591142003860947088290849 : Int) * (30068223211585303969 : Int) * (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 : Int) = (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681 : Int) * 2013198302072273609817903404702329084955651727344140969415711263452928526191945029808947117230687937647140051465249 * 72573373466096371398049 := rfl
  have hBridge15 : (q11EdgeS003G028082P06LogP5 * (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681) (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681 : Int) * 146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 = (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681 : Int) * 146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 := rfl
  have hBridge19 : (q11EdgeS003G028082P06LogP5 * (q11EdgeS003G028082P06LogY ^ 2)) = q11EdgeS003G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06LogY ^ 2) 5 q11EdgeS003G028082P06LogP5 q11EdgeS003G028082P06LogP6 q11EdgeS003G028082P06LogP5_exact hBridge19
def q11EdgeS003G028082P06LogPositive : QI := ⟨((717356689205 : Rat) / 1099511627776), ((717356689207 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P06LogPositive_exact : logPos q11EdgeS003G028082P06LogArgument q11EdgeS003G028082P06LogK = q11EdgeS003G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G028082P06LogArgument q11EdgeS003G028082P06LogK q11EdgeS003G028082P06LogDown q11EdgeS003G028082P06LogUp q11EdgeS003G028082P06LogY q11EdgeS003G028082P06LogH0 q11EdgeS003G028082P06LogP6 q11EdgeS003G028082P06LogPositive
    q11EdgeS003G028082P06LogDown_exact q11EdgeS003G028082P06LogUp_exact q11EdgeS003G028082P06LogY_exact q11EdgeS003G028082P06LogH0_exact q11EdgeS003G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06LogDown = N3.frac (131955503535) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G028082P06LogUp = N3.frac (1055644028281) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G028082P06LogY = N3.frac (-5483449937) (269394457007) := rfl
  have hBridge7 : q11EdgeS003G028082P06LogH0 = N3.frac (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716) (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255) := rfl
  have hBridge8 : q11EdgeS003G028082P06LogP6 = N3.frac (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681) (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (131955503535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131955503534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (269394457007 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269394457006 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-5483449937 : Int) * 1 < (0 : Int) * 269394457007 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5483449936 rfl
  have hBridge16 : q11EdgeS003G028082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G028082P06LogY) = N3.frac (5483449937) (269394457007) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-5483449937) (269394457007))
  have hInt18 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-5483449937 : Int) * (996670819896077155384198901944522753338518552182991987630197063595586464030192730483851010095102405453602878055169716 : Int) * (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) = (-5465194544568882624238624679663162469289166094641158627042308867670803589664413094069530800823375649193107158094639061724507892 : Int) * 269394457007 * 996533159525775436859862185327652897053047605035349779860777075409199620465012789755428823029190529135334325475298255 := rfl
  have hBridge22 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0) = N3.frac (-5465194544568882624238624679663162469289166094641158627042308867670803589664413094069530800823375649193107158094639061724507892) (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5465194544568882624238624679663162469289166094641158627042308867670803589664413094069530800823375649193107158094639061724507892 : Int) * (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) = (-10930389089137765248477249359326324938578332189282317254084617735341607179328826188139061601646751298386214316189278123449015784 : Int) * 1 * 268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) = N3.frac (-10930389089137765248477249359326324938578332189282317254084617735341607179328826188139061601646751298386214316189278123449015784) (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39359767292077994260003784121084531440050622475977396676084390194925135404896874777802051664357553086236069243979356116048766930995641799297618151407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5483449937 : Int) * (739003667052864474221721413312691120098223313687951006202803445763814833387225696748666090890692197875571766346079681 : Int) * (39359767292077994260003784121084531440050622475977396676084390194925135404896874777802051664357553086236069243979356116048766930995641799297618151407 : Int) = (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 269394457007 * 146104592237602209143971246064193268525941755350577997930485793957563628887857664330439612623672044588023445975591071624089241857069899201 := rfl
  have hBridge32 : ((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) = N3.frac (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097) (39359767292077994260003784121084531440050622475977396676084390194925135404896874777802051664357553086236069243979356116048766930995641799297618151407) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (269394457007 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-5483449937 : Int) * (-5483449937 : Int) * (72573373466096371398049 : Int) = (30068223211585303969 : Int) * 269394457007 * 269394457007 := rfl
  have hBridge37 : (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) = N3.frac (30068223211585303969) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G028082P06LogY ^ 2) = (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogY) := pow_two q11EdgeS003G028082P06LogY
  have hBridge39 : (q11EdgeS003G028082P06LogY ^ 2) = N3.frac (30068223211585303969) (72573373466096371398049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 72573373466096371398049 - (30068223211585303969 : Int) * 1) * (72573373466096371398049 : Int) = (72543305242884786094080 : Int) * 1 * 72573373466096371398049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2)) = N3.frac (72543305242884786094080) (72573373466096371398049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39359767292077994260003784121084531440050622475977396676084390194925135404896874777802051664357553086236069243979356116048766930995641799297618151407 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (72573373466096371398049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (39343459957693888036804823927693149294642614877013095802975635930203006821815516685617276791147481075365235375315713381887384854003036825031477821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (72543305242884786094080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 72573373466096371398049 * (39343459957693888036804823927693149294642614877013095802975635930203006821815516685617276791147481075365235375315713381887384854003036825031477821440 : Int) = (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 39359767292077994260003784121084531440050622475977396676084390194925135404896874777802051664357553086236069243979356116048766930995641799297618151407 * (72543305242884786094080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))) = N3.frac (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097) (39343459957693888036804823927693149294642614877013095802975635930203006821815516685617276791147481075365235375315713381887384854003036825031477821440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39343459957693888036804823927693149294642614877013095802975635930203006821815516685617276791147481075365235375315713381887384854003036825031477821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * (19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 : Int) = (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 1 * 39343459957693888036804823927693149294642614877013095802975635930203006821815516685617276791147481075365235375315713381887384854003036825031477821440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2)))) = N3.frac (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097) (19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G028082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G028082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1055644028281 : Int) * 137438953472 - (131955503535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1055644028280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (131955503535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (1055644028280 : Int) = (1 : Int) * 1099511627776 * (131955503535 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) / q11EdgeS003G028082P06LogDown) = N3.frac (1) (1055644028280) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10930389089137765248477249359326324938578332189282317254084617735341607179328826188139061601646751298386214316189278123449015784 : Int) * 19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 - (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785) * (43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584 : Int) = (-1762059004704040682851088211001793414052928011201531770522187919635661078945706882930447350182273654657545215023308286025328273165907737589005099455 : Int) * 268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 * 19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) = N3.frac (-1762059004704040682851088211001793414052928011201531770522187919635661078945706882930447350182273654657545215023308286025328273165907737589005099455) (43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G028082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1762059004704040682851088211001793414052928011201531770522187919635661078945706882930447350182273654657545215023308286025328273165907737589005099455 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584) * (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Int) = (13463893019084665936561341738536460379977713417106021663087759667700768094538474832795976265635035499139081615164158520088356201136122576172088717784849761276289589 : Int) * 43277805953463276840485306320462464224106876364714405383273199523223307503997068354179004470262229182901758912847284720076123339403340507534625603584 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogK : Rat) * L2.lo)) = N3.frac (13463893019084665936561341738536460379977713417106021663087759667700768094538474832795976265635035499139081615164158520088356201136122576172088717784849761276289589) (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10930389089137765248477249359326324938578332189282317254084617735341607179328826188139061601646751298386214316189278123449015784 : Int) * 19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 + (4052289611543798676840636407861027083803062063254126182621849163896973365016848243441254180928602406327195536009389346976430097 : Int) * 268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785) * (72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640 : Int) = (-2936765007840067804722096894518334499791382018344905418922424077595571539570284577682167778960332537310672827712037392395814354679110707437181345047 : Int) * 268460509399916383433480786569195454583376230033019852985911024286934824087642605337474000110385879507160403828826580597099622785 * 19671729978846944018402411963846574647321307438506547901487817965101503410907758342808638395573740537682617687657856690943692427001518412515738910720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) = N3.frac (-2936765007840067804722096894518334499791382018344905418922424077595571539570284577682167778960332537310672827712037392395814354679110707437181345047) (72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1055644028280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2936765007840067804722096894518334499791382018344905418922424077595571539570284577682167778960332537310672827712037392395814354679110707437181345047 : Int) * 1055644028280 + (1 : Int) * 72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640) * (216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920 : Int) = (-8810295023315220461608043314313866402528092629529391063299611207241254032385832081572736576407986789936568217816387638117049580353767494344342001477 : Int) * 72129676589105461400808843867437440373511460607857342305455332538705512506661780590298340783770381971502931521412141200126872232338900845891042672640 * 1055644028280 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) / q11EdgeS003G028082P06LogDown)) = N3.frac (-8810295023315220461608043314313866402528092629529391063299611207241254032385832081572736576407986789936568217816387638117049580353767494344342001477) (216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G028082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8810295023315220461608043314313866402528092629529391063299611207241254032385832081572736576407986789936568217816387638117049580353767494344342001477 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920) * (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Int) = (13463893019104214634306072379945611176099212856162473471104714354128897613930399531691966323773250261361567432086486032631471872297774913933115492429226201566518731 : Int) * 216389029767316384202426531602312321120534381823572026916365997616116537519985341770895022351311145914508794564236423600380616697016702537673128017920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) / q11EdgeS003G028082P06LogDown)) + ((q11EdgeS003G028082P06LogK : Rat) * L2.hi)) = N3.frac (13463893019104214634306072379945611176099212856162473471104714354128897613930399531691966323773250261361567432086486032631471872297774913933115492429226201566518731) (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (717356689205 : Int) * 20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 ≤ (13463893019084665936561341738536460379977713417106021663087759667700768094538474832795976265635035499139081615164158520088356201136122576172088717784849761276289589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11719922844375985408097927582947252398723785659400300710658416739467574931408465293396627544923409455679870767927807463679055612403056242161481972498177274952024064 rfl
  have hInt115 : (13463893019084665936561341738536460379977713417106021663087759667700768094538474832795976265635035499139081615164158520088356201136122576172088717784849761276289589 : Int) * 1099511627776 < ((717356689205 : Int)+1) * 20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8916543159739728112183533331885084133919950400129197095544090052230550671312304757691230879388337705661681448052381249430973293180964614473910027501822725047975935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogK : Rat) * L2.lo))) = N3.frac (717356689205) 1099511627776 := root129_rdn_cert (717356689205 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((717356689207 : Int)-1) * 20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 < (13463893019104214634306072379945611176099212856162473471104714354128897613930399531691966323773250261361567432086486032631471872297774913933115492429226201566518731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12577477318470079550256408933511071572910286587490896785480253049341132721436394184970158322529834327679768426817787732172129428241335667883553360512491063403872255 rfl
  have hInt119 : (13463893019104214634306072379945611176099212856162473471104714354128897613930399531691966323773250261361567432086486032631471872297774913933115492429226201566518731 : Int) * 1099511627776 ≤ (717356689207 : Int) * 20636466004115713520281460914832336532643736059529497806202506791698125602720770051087858424311747161341552215980188713110028905584020856635392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8058988685645633970025051981321264959733449472038601020722253742356992881284375866117700101781912833661783789162400980937899477342685188751838639487508936596127744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) / q11EdgeS003G028082P06LogDown)) + ((q11EdgeS003G028082P06LogK : Rat) * L2.hi))) = N3.frac (717356689207) 1099511627776 := root129_rup_cert (717356689207 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G028082P06LogPositive.lo = N3.frac (717356689205) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G028082P06LogPositive.hi = N3.frac (717356689207) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (717356689205 : Int) * 1099511627776 = (717356689205 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogK : Rat) * L2.lo))) = q11EdgeS003G028082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (717356689207 : Int) * 1099511627776 = (717356689207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G028082P06LogY * q11EdgeS003G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G028082P06LogY) * q11EdgeS003G028082P06LogP6) / ((1 : Rat) - (q11EdgeS003G028082P06LogY ^ 2))))) + ((q11EdgeS003G028082P06LogUp - q11EdgeS003G028082P06LogDown) / q11EdgeS003G028082P06LogDown)) + ((q11EdgeS003G028082P06LogK : Rat) * L2.hi))) = q11EdgeS003G028082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G028082P06LogValue : QI := ⟨((717356689205 : Rat) / 1099511627776), ((717356689207 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G028082P06LogValue_exact : logI q11EdgeS003G028082P06LogArgument = q11EdgeS003G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G028082P06LogArgument q11EdgeS003G028082P06LogK q11EdgeS003G028082P06LogPositive q11EdgeS003G028082P06LogValue q11EdgeS003G028082P06LogK_exact q11EdgeS003G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06LogArgument = N3.frac (81678234302535243180874965718247274798481) (42536198730805878937137606755112025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (42536198730805878937137606755112025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42536198730805878937137606755112024999999 rfl
  have hInt7 : (0 : Int) * 42536198730805878937137606755112025000000 < (81678234302535243180874965718247274798481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81678234302535243180874965718247274798480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P06LogPositive.lo = N3.frac (717356689205) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G028082P06LogPositive.hi = N3.frac (717356689207) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G028082P06LogValue.lo = N3.frac (717356689205) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G028082P06LogValue.hi = N3.frac (717356689207) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (717356689205 : Int) * 1099511627776 = (717356689205 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G028082P06LogPositive.lo = q11EdgeS003G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (717356689207 : Int) * 1099511627776 = (717356689207 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G028082P06LogPositive.hi = q11EdgeS003G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G028082P06AtanMagnitude : Rat := ((274099235364281622441 : Rat) / 80918746130000000000)
def q11EdgeS003G028082P06AtanReduced : Rat := ((80918746130000000000 : Rat) / 274099235364281622441)
def q11EdgeS003G028082P06AtanRatio : Rat := ((49575749155718377559 : Rat) / 1177315687587126489764)
def q11EdgeS003G028082P06AtanDown : Rat := ((46299487237 : Rat) / 1099511627776)
def q11EdgeS003G028082P06AtanUp : Rat := ((23149743619 : Rat) / 549755813888)
def q11EdgeS003G028082P06AtanIndex : Nat := 1
theorem q11EdgeS003G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G028082P06AtanArgument = q11EdgeS003G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G028082P06AtanArgument = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (0 : Int) * 80918746130000000000 ≤ (274099235364281622441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274099235364281622441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G028082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G028082P06AtanMagnitude = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (274099235364281622441 : Int) * 80918746130000000000 = (274099235364281622441 : Int) * 80918746130000000000 := rfl
  have hBridge11 : q11EdgeS003G028082P06AtanArgument = q11EdgeS003G028082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G028082P06AtanMagnitude = q11EdgeS003G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G028082P06AtanMagnitude = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt5 : (1 : Int) * 80918746130000000000 < (274099235364281622441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193180489234281622440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (80918746130000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 80918746130000000000 * (274099235364281622441 : Int) = (80918746130000000000 : Int) * 1 * (274099235364281622441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G028082P06AtanMagnitude) = N3.frac (80918746130000000000) (274099235364281622441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G028082P06AtanReduced = N3.frac (80918746130000000000) (274099235364281622441) := rfl
  have hInt14 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (80918746130000000000 : Int) * 274099235364281622441 = (80918746130000000000 : Int) * 274099235364281622441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G028082P06AtanMagnitude) = q11EdgeS003G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G028082P06AtanIndex_exact : atIdx q11EdgeS003G028082P06AtanReduced = q11EdgeS003G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G028082P06AtanReduced = N3.frac (80918746130000000000) (274099235364281622441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (274099235364281622441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274099235364281622440 rfl
  have hInt12 : (1 : Int) * 274099235364281622441 ≤ (80918746130000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 373250733675718377559 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G028082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (274099235364281622441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274099235364281622440 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (80918746130000000000 : Int) * 8 < (3 : Int) * 274099235364281622441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174947737052844867322 rfl
  have hBridge25 : q11EdgeS003G028082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G028082P06AtanIndex]
theorem q11EdgeS003G028082P06AtanRatio_exact : (q11EdgeS003G028082P06AtanReduced - (q11EdgeS003G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G028082P06AtanReduced * ((q11EdgeS003G028082P06AtanIndex : Rat) / 4)) = q11EdgeS003G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G028082P06AtanReduced = N3.frac (80918746130000000000) (274099235364281622441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G028082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G028082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G028082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1096396941457126489764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((80918746130000000000 : Int) * 4 - (1 : Int) * 274099235364281622441) * (1096396941457126489764 : Int) = (49575749155718377559 : Int) * 274099235364281622441 * 4 := rfl
  have hBridge16 : (q11EdgeS003G028082P06AtanReduced - ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (49575749155718377559) (1096396941457126489764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (80918746130000000000 : Int) * (1 : Int) * (274099235364281622441 : Int) = (20229686532500000000 : Int) * 274099235364281622441 * 4 := rfl
  have hBridge22 : (q11EdgeS003G028082P06AtanReduced * ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (20229686532500000000) (274099235364281622441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 274099235364281622441 + (20229686532500000000 : Int) * 1) * (274099235364281622441 : Int) = (294328921896781622441 : Int) * 1 * 274099235364281622441 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G028082P06AtanReduced * ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (294328921896781622441) (274099235364281622441) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1096396941457126489764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (274099235364281622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1177315687587126489764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294328921896781622441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (49575749155718377559 : Int) * 274099235364281622441 * (1177315687587126489764 : Int) = (49575749155718377559 : Int) * 1096396941457126489764 * (294328921896781622441 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P06AtanReduced - ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P06AtanReduced * ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (49575749155718377559) (1177315687587126489764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G028082P06AtanRatio = N3.frac (49575749155718377559) (1177315687587126489764) := rfl
  have hInt35 : (1177315687587126489764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1177315687587126489764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (49575749155718377559 : Int) * 1177315687587126489764 = (49575749155718377559 : Int) * 1177315687587126489764 := rfl
  have hBridge38 : ((q11EdgeS003G028082P06AtanReduced - ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G028082P06AtanReduced * ((q11EdgeS003G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G028082P06AtanDown_exact : rdn q11EdgeS003G028082P06AtanRatio = q11EdgeS003G028082P06AtanDown := by
  have hBridge1 : q11EdgeS003G028082P06AtanRatio = N3.frac (49575749155718377559) (1177315687587126489764) := rfl
  have hInt2 : 0 < (1177315687587126489764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46299487237 : Int) * 1177315687587126489764 ≤ (49575749155718377559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1058528770200910336716 rfl
  have hInt4 : (49575749155718377559 : Int) * 1099511627776 < ((46299487237 : Int)+1) * 1177315687587126489764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118786917386216153047 rfl
  have hBridge5 : (rdn q11EdgeS003G028082P06AtanRatio) = N3.frac (46299487237) 1099511627776 := root129_rdn_cert (46299487237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46299487237 : Int) * 1099511627776 = (46299487237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G028082P06AtanRatio) = q11EdgeS003G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G028082P06AtanUp_exact : rup q11EdgeS003G028082P06AtanRatio = q11EdgeS003G028082P06AtanUp := by
  have hBridge1 : q11EdgeS003G028082P06AtanRatio = N3.frac (49575749155718377559) (1177315687587126489764) := rfl
  have hInt2 : 0 < (1177315687587126489764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46299487238 : Int)-1) * 1177315687587126489764 < (49575749155718377559 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1058528770200910336715 rfl
  have hInt4 : (49575749155718377559 : Int) * 1099511627776 ≤ (46299487238 : Int) * 1177315687587126489764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118786917386216153048 rfl
  have hBridge5 : (rup q11EdgeS003G028082P06AtanRatio) = N3.frac (46299487238) 1099511627776 := root129_rup_cert (46299487238 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G028082P06AtanUp = N3.frac (23149743619) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46299487238 : Int) * 549755813888 = (23149743619 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G028082P06AtanRatio) = q11EdgeS003G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G028082P06AtanH0 : Rat := ((8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G028082P06AtanH1 : Rat := ((2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G028082P06AtanH2 : Rat := ((1222876347723563092884108217566266346902573455487894462081395576275863916013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G028082P06AtanH3 : Rat := ((144489405724847236916143560244026981470129783433679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G028082P06AtanH4 : Rat := ((13278891233095238788720415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G028082P06AtanP1 : Rat := ((2143642518409125894169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G028082P06AtanP2 : Rat := ((4595203246731419648078257352363583788200561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G028082P06AtanP3 : Rat := ((9850473060425132321328433441979478345015278993993504830632428809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G028082P06AtanP4 : Rat := ((21115892878770980398609746396803933825708881870409291873166658668591214400250360714721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G028082P06AtanP5 : Rat := ((45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G028082P06AtanP6 : Rat := ((97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G028082P06AtanH6_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 6 0 = q11EdgeS003G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G028082P06AtanH5_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 5 1 = q11EdgeS003G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2143642518409125894169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH6)) = q11EdgeS003G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 5 0 q11EdgeS003G028082P06AtanH6 q11EdgeS003G028082P06AtanH5 q11EdgeS003G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a0a0b69925be273 : q11EdgeS003G028082P06AtanH4 = N3.frac (13278891233095238788720415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanH4_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 4 2 = q11EdgeS003G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH4 = N3.frac (13278891233095238788720415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a0a0b69925be273
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2143642518409125894169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2143642518409125894169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH5) = N3.frac (-2143642518409125894169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2143642518409125894169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278891233095238788720415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH5)) = N3.frac (13278891233095238788720415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278891233095238788720415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278891233095238788720415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH5)) = q11EdgeS003G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 4 1 q11EdgeS003G028082P06AtanH5 q11EdgeS003G028082P06AtanH4 q11EdgeS003G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_df77a944459c3eaa : q11EdgeS003G028082P06AtanH3 = N3.frac (144489405724847236916143560244026981470129783433679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanH3_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 3 3 = q11EdgeS003G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH3 = N3.frac (144489405724847236916143560244026981470129783433679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df77a944459c3eaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH4 = N3.frac (13278891233095238788720415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a0a0b69925be273
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2143642518409125894169 : Int) * (13278891233095238788720415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28465195844593140860176884983576782258219760135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH4) = N3.frac (-28465195844593140860176884983576782258219760135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28465195844593140860176884983576782258219760135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144489405724847236916143560244026981470129783433679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH4)) = N3.frac (144489405724847236916143560244026981470129783433679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144489405724847236916143560244026981470129783433679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144489405724847236916143560244026981470129783433679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH4)) = q11EdgeS003G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 3 2 q11EdgeS003G028082P06AtanH4 q11EdgeS003G028082P06AtanH3 q11EdgeS003G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37895dadbc790984 : q11EdgeS003G028082P06AtanH2 = N3.frac (1222876347723563092884108217566266346902573455487894462081395576275863916013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanH2_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 2 4 = q11EdgeS003G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH2 = N3.frac (1222876347723563092884108217566266346902573455487894462081395576275863916013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37895dadbc790984
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH3 = N3.frac (144489405724847236916143560244026981470129783433679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_df77a944459c3eaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2143642518409125894169 : Int) * (144489405724847236916143560244026981470129783433679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-309733633571449503423390089715236913174577009381895179375504243984317751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH3) = N3.frac (-309733633571449503423390089715236913174577009381895179375504243984317751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-309733633571449503423390089715236913174577009381895179375504243984317751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222876347723563092884108217566266346902573455487894462081395576275863916013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH3)) = N3.frac (1222876347723563092884108217566266346902573455487894462081395576275863916013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222876347723563092884108217566266346902573455487894462081395576275863916013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222876347723563092884108217566266346902573455487894462081395576275863916013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH3)) = q11EdgeS003G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 2 3 q11EdgeS003G028082P06AtanH3 q11EdgeS003G028082P06AtanH2 q11EdgeS003G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6215207a6aca4a1d : q11EdgeS003G028082P06AtanH1 = N3.frac (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanH1_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 1 5 = q11EdgeS003G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH1 = N3.frac (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6215207a6aca4a1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH2 = N3.frac (1222876347723563092884108217566266346902573455487894462081395576275863916013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_37895dadbc790984
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2143642518409125894169 : Int) * (1222876347723563092884108217566266346902573455487894462081395576275863916013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2621409733737092735582481339695140999334853574989359511718107276036208217550711708385780542428197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH2) = N3.frac (-2621409733737092735582481339695140999334853574989359511718107276036208217550711708385780542428197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2621409733737092735582481339695140999334853574989359511718107276036208217550711708385780542428197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH2)) = N3.frac (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH2)) = q11EdgeS003G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 1 4 q11EdgeS003G028082P06AtanH2 q11EdgeS003G028082P06AtanH1 q11EdgeS003G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_23dd56931c198d59 : q11EdgeS003G028082P06AtanH0 = N3.frac (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanH0_exact : hsum (-q11EdgeS003G028082P06AtanDown ^ 2) 0 6 = q11EdgeS003G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge8 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (-2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G028082P06AtanH0 = N3.frac (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23dd56931c198d59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G028082P06AtanH1 = N3.frac (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6215207a6aca4a1d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2143642518409125894169 : Int) * (2464443616754914052430667589286137551366788869746944589777114949758627575059089123568135429869317083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5282886121097798646559998853343765948450556304417979987661747327724286957456995825000320978140551222283908536399761789027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH1) = N3.frac (-5282886121097798646559998853343765948450556304417979987661747327724286957456995825000320978140551222283908536399761789027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5282886121097798646559998853343765948450556304417979987661747327724286957456995825000320978140551222283908536399761789027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH1)) = N3.frac (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G028082P06AtanDown ^ 2)) * q11EdgeS003G028082P06AtanH1)) = q11EdgeS003G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G028082P06AtanDown ^ 2) 0 5 q11EdgeS003G028082P06AtanH1 q11EdgeS003G028082P06AtanH0 q11EdgeS003G028082P06AtanH1_exact hBridge33
theorem q11EdgeS003G028082P06AtanP0_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f3da1a4f1a3c6d2a : q11EdgeS003G028082P06AtanP1 = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP1_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP1 = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3da1a4f1a3c6d2a
  have hBridge2 : q11EdgeS003G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP0 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2143642518409125894169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2143642518409125894169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP0 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 0 q11EdgeS003G028082P06AtanP0 q11EdgeS003G028082P06AtanP1 q11EdgeS003G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f7361a9bd225b28 : q11EdgeS003G028082P06AtanP2 = N3.frac (4595203246731419648078257352363583788200561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP2_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP2 = N3.frac (4595203246731419648078257352363583788200561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f7361a9bd225b28
  have hBridge2 : q11EdgeS003G028082P06AtanP1 = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f3da1a4f1a3c6d2a
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2143642518409125894169 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4595203246731419648078257352363583788200561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP1 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (4595203246731419648078257352363583788200561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4595203246731419648078257352363583788200561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4595203246731419648078257352363583788200561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP1 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 1 q11EdgeS003G028082P06AtanP1 q11EdgeS003G028082P06AtanP2 q11EdgeS003G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_26624e559f87fbce : q11EdgeS003G028082P06AtanP3 = N3.frac (9850473060425132321328433441979478345015278993993504830632428809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP3_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP3 = N3.frac (9850473060425132321328433441979478345015278993993504830632428809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26624e559f87fbce
  have hBridge2 : q11EdgeS003G028082P06AtanP2 = N3.frac (4595203246731419648078257352363583788200561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f7361a9bd225b28
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4595203246731419648078257352363583788200561 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9850473060425132321328433441979478345015278993993504830632428809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP2 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (9850473060425132321328433441979478345015278993993504830632428809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9850473060425132321328433441979478345015278993993504830632428809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9850473060425132321328433441979478345015278993993504830632428809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP2 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 2 q11EdgeS003G028082P06AtanP2 q11EdgeS003G028082P06AtanP3 q11EdgeS003G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_51c2eb65ea350646 : q11EdgeS003G028082P06AtanP4 = N3.frac (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP4_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP4 = N3.frac (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51c2eb65ea350646
  have hBridge2 : q11EdgeS003G028082P06AtanP3 = N3.frac (9850473060425132321328433441979478345015278993993504830632428809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_26624e559f87fbce
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9850473060425132321328433441979478345015278993993504830632428809 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP3 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP3 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 3 q11EdgeS003G028082P06AtanP3 q11EdgeS003G028082P06AtanP4 q11EdgeS003G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f2d100a9e9af02b8 : q11EdgeS003G028082P06AtanP5 = N3.frac (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP5_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP5 = N3.frac (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2d100a9e9af02b8
  have hBridge2 : q11EdgeS003G028082P06AtanP4 = N3.frac (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_51c2eb65ea350646
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21115892878770980398609746396803933825708881870409291873166658668591214400250360714721 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP4 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP4 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 4 q11EdgeS003G028082P06AtanP4 q11EdgeS003G028082P06AtanP5 q11EdgeS003G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6dd4bd7de57358e1 : q11EdgeS003G028082P06AtanP6 = N3.frac (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanP6_exact : (q11EdgeS003G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G028082P06AtanP6 = N3.frac (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dd4bd7de57358e1
  have hBridge2 : q11EdgeS003G028082P06AtanP5 = N3.frac (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2d100a9e9af02b8
  have hBridge3 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46299487237 : Int) * (46299487237 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2143642518409125894169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G028082P06AtanDown ^ 2) = (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanDown) := pow_two q11EdgeS003G028082P06AtanDown
  have hBridge10 : (q11EdgeS003G028082P06AtanDown ^ 2) = N3.frac (2143642518409125894169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45264925789105951722208437338736196397518695977868575417108307541600812514975938699952821992353019046361849 : Int) * (2143642518409125894169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G028082P06AtanP5 * (q11EdgeS003G028082P06AtanDown ^ 2)) = N3.frac (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G028082P06AtanP5 * (q11EdgeS003G028082P06AtanDown ^ 2)) = q11EdgeS003G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G028082P06AtanDown ^ 2) 5 q11EdgeS003G028082P06AtanP5 q11EdgeS003G028082P06AtanP6 q11EdgeS003G028082P06AtanP5_exact hBridge19
def q11EdgeS003G028082P06AtanSeries : QI := ⟨((6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523 : Rat) / (45045 * 2 ^ 520)), ((6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G028082P06AtanShifted : QI := ⟨((4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P06AtanPositive : QI := ⟨((18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G028082P06AtanValue : QI := ⟨((1411479786965 : Rat) / 1099511627776), ((1411479786967 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_08832609978458f2 : q11EdgeS003G028082P06AtanSeries.lo = N3.frac (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b3f93eb50de76b41 : q11EdgeS003G028082P06AtanSeries.hi = N3.frac (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanSeries_exact : atser q11EdgeS003G028082P06AtanRatio = q11EdgeS003G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G028082P06AtanRatio q11EdgeS003G028082P06AtanDown q11EdgeS003G028082P06AtanUp q11EdgeS003G028082P06AtanH0 q11EdgeS003G028082P06AtanP6 q11EdgeS003G028082P06AtanSeries
    q11EdgeS003G028082P06AtanDown_exact q11EdgeS003G028082P06AtanUp_exact q11EdgeS003G028082P06AtanH0_exact q11EdgeS003G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06AtanDown = N3.frac (46299487237) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G028082P06AtanUp = N3.frac (23149743619) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G028082P06AtanH0 = N3.frac (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_23dd56931c198d59
  have hBridge7 : q11EdgeS003G028082P06AtanP6 = N3.frac (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6dd4bd7de57358e1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46299487237 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46299487237 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G028082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46299487237 : Int) * (8942212941450040464511199932137092378603980015848841491970572923085619723330897743566720828137537034703120582349170302758813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (414019873953202376759769852701536574717464944621196494378727579031980433038594371206019489840295966418851957486547417910121088382769681 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) = N3.frac (414019873953202376759769852701536574717464944621196494378727579031980433038594371206019489840295966418851957486547417910121088382769681) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46299487237 : Int) * (97031819514161272556542731555081951404926159489615498345043297409486203953724612530026970441031732189181389727145261138453158481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) = N3.frac (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat)) = N3.frac (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((414019873953202376759769852701536574717464944621196494378727579031980433038594371206019489840295966418851957486547417910121088382769681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) - ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat))) = N3.frac (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((414019873953202376759769852701536574717464944621196494378727579031980433038594371206019489840295966418851957486547417910121088382769681 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4492523489178797379491328560479633971561432940216879199663726770622901662683051636446753997200324945605005823149884930524844101013397806997 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6506751100923068393245814520466941153759217761561222437071992384958744064391755264766804920602897965696913670142583972873120865979755493831548546487258732492733 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) + ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat))) = N3.frac (6506751100923068393245814520466941153759217761561222437071992384958744064391755264766804920602897965696913670142583972873120865979755493831548546487258732492733) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23149743619 : Int) * 1099511627776 - (46299487237 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G028082P06AtanUp - q11EdgeS003G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6506751100923068393245814520466941153759217761561222437071992384958744064391755264766804920602897965696913670142583972873120865979755493831548546487258732492733 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) + ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P06AtanUp - q11EdgeS003G028082P06AtanDown)) = N3.frac (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G028082P06AtanSeries.lo = N3.frac (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08832609978458f2
  have hBridge52 : q11EdgeS003G028082P06AtanSeries.hi = N3.frac (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3f93eb50de76b41
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) - ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat))) = q11EdgeS003G028082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanH0) + ((q11EdgeS003G028082P06AtanDown * q11EdgeS003G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G028082P06AtanUp - q11EdgeS003G028082P06AtanDown)) = q11EdgeS003G028082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3da5d5e4b5aeb904 : q11EdgeS003G028082P06AtanShifted.lo = N3.frac (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79649e4f0b87e80b : q11EdgeS003G028082P06AtanShifted.hi = N3.frac (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanShifted_exact : atanS q11EdgeS003G028082P06AtanReduced = q11EdgeS003G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G028082P06AtanReduced q11EdgeS003G028082P06AtanRatio q11EdgeS003G028082P06AtanIndex q11EdgeS003G028082P06AtanSeries q11EdgeS003G028082P06AtanShifted
    q11EdgeS003G028082P06AtanIndex_exact q11EdgeS003G028082P06AtanRatio_exact q11EdgeS003G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G028082P06AtanSeries.lo = N3.frac (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_08832609978458f2
  have hBridge9 : q11EdgeS003G028082P06AtanSeries.hi = N3.frac (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b3f93eb50de76b41
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6506751100923068362112626740457875313884310837437359014151262109255771210722128744350096398209350125120908469544332099830430511551052925294378926464411930003523 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G028082P06AtanSeries.lo) = N3.frac (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6506751101063687556694798390529525200975250937803668040408336010449194789638080134741941262961217154109408665983478376985484627308080947896022087298880573470653 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G028082P06AtanSeries.hi) = N3.frac (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G028082P06AtanShifted.lo = N3.frac (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da5d5e4b5aeb904
  have hBridge21 : q11EdgeS003G028082P06AtanShifted.hi = N3.frac (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79649e4f0b87e80b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G028082P06AtanSeries.lo) = q11EdgeS003G028082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G028082P06AtanSeries.hi) = q11EdgeS003G028082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G028082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_2cb9165956d2195d : q11EdgeS003G028082P06AtanPositive.lo = N3.frac (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81009dd50b0698cf : q11EdgeS003G028082P06AtanPositive.hi = N3.frac (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G028082P06AtanPositive_exact : atanP q11EdgeS003G028082P06AtanMagnitude = q11EdgeS003G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G028082P06AtanMagnitude q11EdgeS003G028082P06AtanReduced q11EdgeS003G028082P06AtanShifted q11EdgeS003G028082P06AtanPositive
    q11EdgeS003G028082P06AtanReduced_exact q11EdgeS003G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06AtanMagnitude = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (1 : Int) * 80918746130000000000 < (274099235364281622441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193180489234281622440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G028082P06AtanShifted.lo = N3.frac (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3da5d5e4b5aeb904
  have hBridge24 : q11EdgeS003G028082P06AtanShifted.hi = N3.frac (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_79649e4f0b87e80b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4232739587245752648994789940073549215609044514803293080599168118114732411334618096330565989965178400865077737232718697963113820031856933163302949938185291018569005852557535533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P06AtanShifted.hi) = N3.frac (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4232739587232342157538624963889444944511641959160122687253432986442027831878086095129808233021665060310233749247799960782021898406370818866206190067282668825454973383344690899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P06AtanShifted.lo) = N3.frac (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G028082P06AtanPositive.lo = N3.frac (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cb9165956d2195d
  have hBridge46 : q11EdgeS003G028082P06AtanPositive.hi = N3.frac (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81009dd50b0698cf
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G028082P06AtanShifted.hi) = q11EdgeS003G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G028082P06AtanShifted.lo) = q11EdgeS003G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G028082P06AtanValue_exact : atanI q11EdgeS003G028082P06AtanArgument = q11EdgeS003G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G028082P06AtanArgument q11EdgeS003G028082P06AtanMagnitude q11EdgeS003G028082P06AtanPositive q11EdgeS003G028082P06AtanValue
    q11EdgeS003G028082P06AtanMagnitude_exact q11EdgeS003G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06AtanArgument = N3.frac (274099235364281622441) (80918746130000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (80918746130000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80918746129999999999 rfl
  have hInt7 : (0 : Int) * 80918746130000000000 ≤ (274099235364281622441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274099235364281622441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G028082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G028082P06AtanPositive.lo = N3.frac (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2cb9165956d2195d
  have hBridge10 : q11EdgeS003G028082P06AtanPositive.hi = N3.frac (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81009dd50b0698cf
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1411479786965 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10029569676659893249638627080484203914892780137792249372664229999507961788848827140791961118126302500494915571379067226873082841119075395229635915370284252872957197164899991552 rfl
  have hInt13 : (18928633391214744280978178687791849241320388299128633477288614208557884742850083556278039957734708950621599088765134396447115395427875162243800822040429653124915913879588476627 : Int) * 1099511627776 < ((1411479786965 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4715418316608277803835785908875716466267083958608735971563255968081072897056029391679729012755732775391253497273527112987936290991865357779082437156059939127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G028082P06AtanPositive.lo) = N3.frac (1411479786965) 1099511627776 := root129_rdn_cert (1411479786965 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1411479786967 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10029573054697244460828286687423640165983630979404900078805783753749371086344008038480058992480690537854038823918460290328896575424145696640351600578048346013317128443444330495 rfl
  have hInt17 : (18928633391228154772508068603942294367685162919718603472540148660712594249027752987316742888107746573838801527404463310007638162396624248240202677571886979083073538111433042221 : Int) * 1099511627776 ≤ (1411479786967 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4715414938570926592646126301936280215176233116996085265421702213839663599560848493991631138401344738032130244734134049532122556686795056368366751948295845986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G028082P06AtanPositive.hi) = N3.frac (1411479786967) 1099511627776 := root129_rup_cert (1411479786967 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G028082P06AtanValue.lo = N3.frac (1411479786965) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G028082P06AtanValue.hi = N3.frac (1411479786967) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1411479786965 : Int) * 1099511627776 = (1411479786965 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G028082P06AtanPositive.lo) = q11EdgeS003G028082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1411479786967 : Int) * 1099511627776 = (1411479786967 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G028082P06AtanPositive.hi) = q11EdgeS003G028082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G028082P06 : EV := ⟨⟨((-215393097387 : Rat) / 549755813888), ((-430786194771 : Rat) / 1099511627776)⟩, ⟨((717356689205 : Rat) / 2199023255552), ((717356689207 : Rat) / 2199023255552)⟩, ⟨((1411479786965 : Rat) / 1099511627776), ((1411479786967 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G028082P06AtU_exact : edge q11EdgeS003G028082P06U q11EdgeS003G028082Y = q11EdgeS003G028082P06 := by
  refine q11Edge082_exact q11EdgeS003G028082P06U q11EdgeS003G028082Y q11EdgeS003G028082P06LogArgument q11EdgeS003G028082P06AtanArgument q11EdgeS003G028082P06LogValue q11EdgeS003G028082P06AtanValue q11EdgeS003G028082P06
    q11EdgeS003G028082P06LogArgument_exact q11EdgeS003G028082P06AtanArgument_exact q11EdgeS003G028082P06LogValue_exact q11EdgeS003G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G028082P06U = N3.frac (274099235364281622441) (206243057412379045000) := rfl
  have hBridge5 : q11EdgeS003G028082Y = N3.frac (16183749226000000) (41248611482475809) := rfl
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
  have hInt17 : 0 < (206243057412379045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206243057412379044999 rfl
  have hInt18 : (0 : Int) * 206243057412379045000 ≤ (274099235364281622441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 274099235364281622441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G028082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (41248611482475809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41248611482475808 rfl
  have hInt22 : (0 : Int) * 41248611482475809 ≤ (16183749226000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16183749226000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G028082P06LogValue.lo = N3.frac (717356689205) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G028082P06LogValue.hi = N3.frac (717356689207) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (717356689205 : Int) * (2199023255552 : Int) = (717356689205 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) = N3.frac (717356689205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (717356689207 : Int) * (2199023255552 : Int) = (717356689207 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) = N3.frac (717356689207) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G028082P06AtanValue.lo = N3.frac (1411479786965) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G028082P06AtanValue.hi = N3.frac (1411479786967) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((717356689205 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1481666566347 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1481666566347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (274099235364281622441 : Int) * (-1481666566347 : Int) * (453533279545967812521324707840000 : Int) = (-406123672900533345250470730593027 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (-406123672900533345250470730593027) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16183749226000000 : Int) * (1411479786965 : Int) * (354322874645287353532284928 : Int) = (178461210232886434680390625 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.lo) = N3.frac (178461210232886434680390625) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (453533279545967812521324707840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-406123672900533345250470730593027 : Int) * 354322874645287353532284928 + (178461210232886434680390625 : Int) * 453533279545967812521324707840000) * (453533279545967812521324707840000 : Int) = (-177693323802438708859570730593027 : Int) * 453533279545967812521324707840000 * 354322874645287353532284928 := rfl
  have hBridge57 : ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.lo)) = N3.frac (-177693323802438708859570730593027) (453533279545967812521324707840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((717356689207 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1481666566345 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1481666566345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (206243057412379045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (274099235364281622441 : Int) * (-1481666566345 : Int) * (90706655909193562504264941568000 : Int) = (-81224734579997029355948433469629 : Int) * 206243057412379045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (-81224734579997029355948433469629) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (41248611482475809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16183749226000000 : Int) * (1411479786967 : Int) * (354322874645287353532284928 : Int) = (178461210233139305762046875 : Int) * 41248611482475809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.hi) = N3.frac (178461210233139305762046875) (354322874645287353532284928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (354322874645287353532284928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (90706655909193562504264941568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81224734579997029355948433469629 : Int) * 354322874645287353532284928 + (178461210233139305762046875 : Int) * 90706655909193562504264941568000) * (90706655909193562504264941568000 : Int) = (-35538664760313367080864433469629 : Int) * 90706655909193562504264941568000 * 354322874645287353532284928 := rfl
  have hBridge77 : ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.hi)) = N3.frac (-35538664760313367080864433469629) (90706655909193562504264941568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (453533279545967812521324707840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-430786194774 : Int) * 453533279545967812521324707840000 ≤ (-177693323802438708859570730593027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33049754487735029116206263042048 rfl
  have hInt80 : (-177693323802438708859570730593027 : Int) * 1099511627776 < ((-430786194774 : Int)+1) * 453533279545967812521324707840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420483525058232783405118444797951 rfl
  have hBridge81 : (rdn ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.lo))) = N3.frac (-430786194774) 1099511627776 := root129_rdn_cert (-430786194774 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90706655909193562504264941568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-430786194771 : Int)-1) * 90706655909193562504264941568000 < (-35538664760313367080864433469629 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16923639478166533627809833680895 rfl
  have hInt84 : (-35538664760313367080864433469629 : Int) * 1099511627776 ≤ (-430786194771 : Int) * 90706655909193562504264941568000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73783016431027028876455107887104 rfl
  have hBridge85 : (rup ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.hi))) = N3.frac (-430786194771) 1099511627776 := root129_rup_cert (-430786194771 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G028082P06.g.lo = N3.frac (-215393097387) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-430786194774 : Int) * 549755813888 = (-215393097387 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.lo))) = q11EdgeS003G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G028082P06.g.hi = N3.frac (-430786194771) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-430786194771 : Int) * 1099511627776 = (-430786194771 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G028082Y * q11EdgeS003G028082P06AtanValue.hi))) = q11EdgeS003G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G028082P06.l.lo = N3.frac (717356689205) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (717356689205 : Int) * 2199023255552 = (717356689205 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.lo) = q11EdgeS003G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G028082P06.l.hi = N3.frac (717356689207) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (717356689207 : Int) * 2199023255552 = (717356689207 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G028082P06LogValue.hi) = q11EdgeS003G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G028082P06.a.lo = N3.frac (1411479786965) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1411479786965 : Int) * 1099511627776 = (1411479786965 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G028082P06AtanValue.lo = q11EdgeS003G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G028082P06.a.hi = N3.frac (1411479786967) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1411479786967 : Int) * 1099511627776 = (1411479786967 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G028082P06AtanValue.hi = q11EdgeS003G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G028082P06_exact : edge (q11EdgeS003G028082X - pinnedEdge 6) q11EdgeS003G028082Y = q11EdgeS003G028082P06 := by
  rw [q11EdgeS003G028082P06U_exact]
  exact q11EdgeS003G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
