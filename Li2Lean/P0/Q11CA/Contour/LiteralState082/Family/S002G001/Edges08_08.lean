/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082P08U : Rat := ((5754572418906249881831 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082P08LogArgument : Rat := ((33628719557937938366244652723034701463912561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082P08AtanArgument : Rat := ((822081774129464268833 : Rat) / 102381423050000000000)
theorem q11EdgeS002G001082P08U_exact : q11EdgeS002G001082X - pinnedEdge 8 = q11EdgeS002G001082P08U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 32 - (40 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (5754572418906249881831 : Int) * 5019588331019675845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G001082X - pinnedEdge 8) = N3.frac (5754572418906249881831) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082P08U = N3.frac (5754572418906249881831) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5754572418906249881831 : Int) * 5019588331019675845000 = (5754572418906249881831 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X - pinnedEdge 8) = q11EdgeS002G001082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082P08LogArgument_exact : q11EdgeS002G001082P08U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082P08LogArgument := by
  have hBridge1 : q11EdgeS002G001082P08U = N3.frac (5754572418906249881831) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5754572418906249881831 : Int) * (5754572418906249881831 : Int) * (25196267012908894844929516528876464025000000 : Int) = (33115103724436527872422152723034701463912561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082P08U * q11EdgeS002G001082P08U) = N3.frac (33115103724436527872422152723034701463912561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08U ^ 2) = (q11EdgeS002G001082P08U * q11EdgeS002G001082P08U) := pow_two q11EdgeS002G001082P08U
  have hBridge8 : (q11EdgeS002G001082P08U ^ 2) = N3.frac (33115103724436527872422152723034701463912561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((33115103724436527872422152723034701463912561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082P08U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082P08LogArgument = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 = (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082P08U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082P08AtanArgument_exact : q11EdgeS002G001082P08U / q11EdgeS002G001082Y = q11EdgeS002G001082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G001082P08U = N3.frac (5754572418906249881831) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5754572418906249881831 : Int) * 1003917666203935169 * (102381423050000000000 : Int) = (822081774129464268833 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082P08U / q11EdgeS002G001082Y) = N3.frac (822081774129464268833) (102381423050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082P08AtanArgument = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hInt10 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (822081774129464268833 : Int) * 102381423050000000000 = (822081774129464268833 : Int) * 102381423050000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082P08U / q11EdgeS002G001082Y) = q11EdgeS002G001082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082P08LogK : Int := 1
def q11EdgeS002G001082P08LogDown : Rat := ((733742981891 : Rat) / 1099511627776)
def q11EdgeS002G001082P08LogUp : Rat := ((183435745473 : Rat) / 274877906944)
def q11EdgeS002G001082P08LogY : Rat := ((-365768645885 : Rat) / 1833254609667)
theorem q11EdgeS002G001082P08LogK_exact : logRed q11EdgeS002G001082P08LogArgument = q11EdgeS002G001082P08LogK := by
  have hBridge1 : q11EdgeS002G001082P08LogArgument = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9535942895056419923865499169285081587985041 : Int) * 33628719557937938366244652723034701463912561 + (-12727343664601871895946579689507648128030248 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082P08LogArgument.num = (33628719557937938366244652723034701463912561 : Int) ∧ q11EdgeS002G001082P08LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (9535942895056419923865499169285081587985041) (-12727343664601871895946579689507648128030248) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33628719557937938366244652723034701463912561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33628719557937938366244652723034701463912561 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33628719557937938366244652723034701463912561 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33628719557937938366244652723034701463912561 : Int) * 1 * (25196267012908894844929516528876464025000000 : Int) = (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082P08LogArgument / pow2z (0 : Int)) = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt41 : (4 : Int) * 25196267012908894844929516528876464025000000 < (33628719557937938366244652723034701463912561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101090622178235719015892053598248291737682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G001082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G001082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33628719557937938366244652723034701463912561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G001082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G001082P08LogDown_exact : rdn (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK) = q11EdgeS002G001082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogArgument = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33628719557937938366244652723034701463912561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK) = N3.frac (33628719557937938366244652723034701463912561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50392534025817789689859033057752928050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733742981891 : Int) * 50392534025817789689859033057752928050000000 ≤ (33628719557937938366244652723034701463912561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23725968183337168522138453777334124292894336 rfl
  have hInt18 : (33628719557937938366244652723034701463912561 : Int) * 1099511627776 < ((733742981891 : Int)+1) * 50392534025817789689859033057752928050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26666565842480621167720579280418803757105663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK)) = N3.frac (733742981891) 1099511627776 := root129_rdn_cert (733742981891 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P08LogDown = N3.frac (733742981891) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733742981891 : Int) * 1099511627776 = (733742981891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK)) = q11EdgeS002G001082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P08LogUp_exact : rup (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK) = q11EdgeS002G001082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G001082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G001082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogArgument = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50392534025817789689859033057752928050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33628719557937938366244652723034701463912561 : Int) * 1 * (50392534025817789689859033057752928050000000 : Int) = (33628719557937938366244652723034701463912561 : Int) * 25196267012908894844929516528876464025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK) = N3.frac (33628719557937938366244652723034701463912561) (50392534025817789689859033057752928050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50392534025817789689859033057752928050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733742981892 : Int)-1) * 50392534025817789689859033057752928050000000 < (33628719557937938366244652723034701463912561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23725968183337168522138453777334124292894335 rfl
  have hInt18 : (33628719557937938366244652723034701463912561 : Int) * 1099511627776 ≤ (733742981892 : Int) * 50392534025817789689859033057752928050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26666565842480621167720579280418803757105664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK)) = N3.frac (733742981892) 1099511627776 := root129_rup_cert (733742981892 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082P08LogUp = N3.frac (183435745473) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733742981892 : Int) * 274877906944 = (183435745473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082P08LogArgument / pow2z q11EdgeS002G001082P08LogK)) = q11EdgeS002G001082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082P08LogY_exact : logCoordinate q11EdgeS002G001082P08LogDown = q11EdgeS002G001082P08LogY := by
  have hBridge1 : q11EdgeS002G001082P08LogDown = N3.frac (733742981891) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733742981891 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365768645885 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082P08LogDown - (1 : Rat)) = N3.frac (-365768645885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733742981891 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833254609667 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082P08LogDown + (1 : Rat)) = N3.frac (1833254609667) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365768645885 : Int) * 1099511627776 * (1833254609667 : Int) = (-365768645885 : Int) * 1099511627776 * (1833254609667 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082P08LogDown - (1 : Rat)) / (q11EdgeS002G001082P08LogDown + (1 : Rat))) = N3.frac (-365768645885) (1833254609667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082P08LogDown = ((q11EdgeS002G001082P08LogDown - (1 : Rat)) / (q11EdgeS002G001082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082P08LogDown = N3.frac (-365768645885) (1833254609667) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt23 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365768645885 : Int) * 1833254609667 = (-365768645885 : Int) * 1833254609667 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082P08LogDown = q11EdgeS002G001082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082P08LogH0 : Rat := ((11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116 : Rat) / 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191)
def q11EdgeS002G001082P08LogH1 : Rat := ((1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493 : Rat) / 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719)
def q11EdgeS002G001082P08LogH2 : Rat := ((1002920143241611487861157174671461225938405348787842242707737846767100856096 : Rat) / 4871651231023682389082549363617631082645296017486246099830883021918345322355)
def q11EdgeS002G001082P08LogH3 : Rat := ((42739519761963438811460442751712512674422676240077 : Rat) / 289908275929622508421488751495705172680232068318239)
def q11EdgeS002G001082P08LogH4 : Rat := ((1413819534197454391676252 : Rat) / 12323015700839449942786593)
def q11EdgeS002G001082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P08LogP1 : Rat := ((133786702312546527433225 : Rat) / 3360822463865304529850889)
def q11EdgeS002G001082P08LogP2 : Rat := ((17898881715665942351372727758467667506833900625 : Rat) / 11295127633621656172265795512819682052476574090321)
def q11EdgeS002G001082P08LogP3 : Rat := ((2394632359821281486081717224922379427970884330628328411854995973265625 : Rat) / 37960918683301421213630254781436086358275033902490229349331556014948145369)
def q11EdgeS002G001082P08LogP4 : Rat := ((320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625 : Rat) / 127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041)
def q11EdgeS002G001082P08LogP5 : Rat := ((42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625 : Rat) / 428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449)
def q11EdgeS002G001082P08LogP6 : Rat := ((5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625 : Rat) / 1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161)
theorem q11EdgeS002G001082P08LogH6_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 6 0 = q11EdgeS002G001082P08LogH6 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082P08LogH5_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 5 1 = q11EdgeS002G001082P08LogH5 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3360822463865304529850889 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH6)) = q11EdgeS002G001082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 5 0 q11EdgeS002G001082P08LogH6 q11EdgeS002G001082P08LogH5 q11EdgeS002G001082P08LogH6_exact hBridge32
theorem q11EdgeS002G001082P08LogH4_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 4 2 = q11EdgeS002G001082P08LogH4 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH4 = N3.frac (1413819534197454391676252) (12323015700839449942786593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36969047102518349828359779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (1 : Int) * (36969047102518349828359779 : Int) = (133786702312546527433225 : Int) * 3360822463865304529850889 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH5) = N3.frac (133786702312546527433225) (36969047102518349828359779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36969047102518349828359779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12323015700839449942786593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36969047102518349828359779 + (133786702312546527433225 : Int) * 9) * (12323015700839449942786593 : Int) = (1413819534197454391676252 : Int) * 9 * 36969047102518349828359779 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH5)) = N3.frac (1413819534197454391676252) (12323015700839449942786593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12323015700839449942786593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12323015700839449942786593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1413819534197454391676252 : Int) * 12323015700839449942786593 = (1413819534197454391676252 : Int) * 12323015700839449942786593 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH5)) = q11EdgeS002G001082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 4 1 q11EdgeS002G001082P08LogH5 q11EdgeS002G001082P08LogH4 q11EdgeS002G001082P08LogH5_exact hBridge32
theorem q11EdgeS002G001082P08LogH3_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 3 3 = q11EdgeS002G001082P08LogH3 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH3 = N3.frac (42739519761963438811460442751712512674422676240077) (289908275929622508421488751495705172680232068318239) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH4 = N3.frac (1413819534197454391676252) (12323015700839449942786593) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12323015700839449942786593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41415467989946072631641250213672167525747438331177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (1413819534197454391676252 : Int) * (41415467989946072631641250213672167525747438331177 : Int) = (189150253145338025688456076862906449810748272700 : Int) * 3360822463865304529850889 * 12323015700839449942786593 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH4) = N3.frac (189150253145338025688456076862906449810748272700) (41415467989946072631641250213672167525747438331177) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41415467989946072631641250213672167525747438331177 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (289908275929622508421488751495705172680232068318239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41415467989946072631641250213672167525747438331177 + (189150253145338025688456076862906449810748272700 : Int) * 7) * (289908275929622508421488751495705172680232068318239 : Int) = (42739519761963438811460442751712512674422676240077 : Int) * 7 * 41415467989946072631641250213672167525747438331177 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH4)) = N3.frac (42739519761963438811460442751712512674422676240077) (289908275929622508421488751495705172680232068318239) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (289908275929622508421488751495705172680232068318239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (289908275929622508421488751495705172680232068318239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42739519761963438811460442751712512674422676240077 : Int) * 289908275929622508421488751495705172680232068318239 = (42739519761963438811460442751712512674422676240077 : Int) * 289908275929622508421488751495705172680232068318239 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH4)) = q11EdgeS002G001082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 3 2 q11EdgeS002G001082P08LogH4 q11EdgeS002G001082P08LogH3 q11EdgeS002G001082P08LogH4_exact hBridge32
theorem q11EdgeS002G001082P08LogH2_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 2 4 = q11EdgeS002G001082P08LogH2 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH2 = N3.frac (1002920143241611487861157174671461225938405348787842242707737846767100856096) (4871651231023682389082549363617631082645296017486246099830883021918345322355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH3 = N3.frac (42739519761963438811460442751712512674422676240077) (289908275929622508421488751495705172680232068318239) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (289908275929622508421488751495705172680232068318239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (974330246204736477816509872723526216529059203497249219966176604383669064471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (42739519761963438811460442751712512674422676240077 : Int) * (974330246204736477816509872723526216529059203497249219966176604383669064471 : Int) = (5717979407375002008929460389587001881869229058118604548312248476686358325 : Int) * 3360822463865304529850889 * 289908275929622508421488751495705172680232068318239 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH3) = N3.frac (5717979407375002008929460389587001881869229058118604548312248476686358325) (974330246204736477816509872723526216529059203497249219966176604383669064471) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (974330246204736477816509872723526216529059203497249219966176604383669064471 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4871651231023682389082549363617631082645296017486246099830883021918345322355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 974330246204736477816509872723526216529059203497249219966176604383669064471 + (5717979407375002008929460389587001881869229058118604548312248476686358325 : Int) * 5) * (4871651231023682389082549363617631082645296017486246099830883021918345322355 : Int) = (1002920143241611487861157174671461225938405348787842242707737846767100856096 : Int) * 5 * 974330246204736477816509872723526216529059203497249219966176604383669064471 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH3)) = N3.frac (1002920143241611487861157174671461225938405348787842242707737846767100856096) (4871651231023682389082549363617631082645296017486246099830883021918345322355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4871651231023682389082549363617631082645296017486246099830883021918345322355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4871651231023682389082549363617631082645296017486246099830883021918345322355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1002920143241611487861157174671461225938405348787842242707737846767100856096 : Int) * 4871651231023682389082549363617631082645296017486246099830883021918345322355 = (1002920143241611487861157174671461225938405348787842242707737846767100856096 : Int) * 4871651231023682389082549363617631082645296017486246099830883021918345322355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH3)) = q11EdgeS002G001082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 2 3 q11EdgeS002G001082P08LogH3 q11EdgeS002G001082P08LogH2 q11EdgeS002G001082P08LogH3_exact hBridge32
theorem q11EdgeS002G001082P08LogH1_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 1 5 = q11EdgeS002G001082P08LogH1 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH1 = N3.frac (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493) (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH2 = N3.frac (1002920143241611487861157174671461225938405348787842242707737846767100856096) (4871651231023682389082549363617631082645296017486246099830883021918345322355) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4871651231023682389082549363617631082645296017486246099830883021918345322355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (1002920143241611487861157174671461225938405348787842242707737846767100856096 : Int) * (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) = (26835475729424399637851104754617440182504699186547961727436241282071856253807142897841769394837920 : Int) * 3360822463865304529850889 * 4871651231023682389082549363617631082645296017486246099830883021918345322355 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH2) = N3.frac (26835475729424399637851104754617440182504699186547961727436241282071856253807142897841769394837920) (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 + (26835475729424399637851104754617440182504699186547961727436241282071856253807142897841769394837920 : Int) * 3) * (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) = (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493 : Int) * 3 * 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH2)) = N3.frac (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493) (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493 : Int) * 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 = (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493 : Int) * 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH2)) = q11EdgeS002G001082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 1 4 q11EdgeS002G001082P08LogH2 q11EdgeS002G001082P08LogH1 q11EdgeS002G001082P08LogH2_exact hBridge32
theorem q11EdgeS002G001082P08LogH0_exact : hsum (q11EdgeS002G001082P08LogY ^ 2) 0 6 = q11EdgeS002G001082P08LogH0 := by
  have hBridge1 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt2 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge6 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge8 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082P08LogH0 = N3.frac (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116) (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082P08LogH1 = N3.frac (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493) (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719) := rfl
  have hInt19 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133786702312546527433225 : Int) * (1118352468618854808722157103714462086113823743344921770035120067255645188369527860205963461314059493 : Int) * (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) = (149620688799612260388976038632592717428198911176159906990257091493924139506351105620056504290216697560598757336314234854925 : Int) * 3360822463865304529850889 * 3274550978668291227252917996879533937793957132475121424923051477920719996347162151924365075757664719 := rfl
  have hBridge23 : ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH1) = N3.frac (149620688799612260388976038632592717428198911176159906990257091493924139506351105620056504290216697560598757336314234854925) (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 + (149620688799612260388976038632592717428198911176159906990257091493924139506351105620056504290216697560598757336314234854925 : Int) * 1) * (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) = (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116 : Int) * 1 * 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH1)) = N3.frac (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116) (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116 : Int) * 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 = (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116 : Int) * 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082P08LogY ^ 2) * q11EdgeS002G001082P08LogH1)) = q11EdgeS002G001082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 0 5 q11EdgeS002G001082P08LogH1 q11EdgeS002G001082P08LogH0 q11EdgeS002G001082P08LogH1_exact hBridge32
theorem q11EdgeS002G001082P08LogP0_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P08LogP0 := by
  have hBridge1 : q11EdgeS002G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082P08LogP1_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P08LogP1 := by
  have hBridge1 : q11EdgeS002G001082P08LogP1 = N3.frac (133786702312546527433225) (3360822463865304529850889) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133786702312546527433225 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP0 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133786702312546527433225 : Int) * 3360822463865304529850889 = (133786702312546527433225 : Int) * 3360822463865304529850889 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP0 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 0 q11EdgeS002G001082P08LogP0 q11EdgeS002G001082P08LogP1 q11EdgeS002G001082P08LogP0_exact hBridge19
theorem q11EdgeS002G001082P08LogP2_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P08LogP2 := by
  have hBridge1 : q11EdgeS002G001082P08LogP2 = N3.frac (17898881715665942351372727758467667506833900625) (11295127633621656172265795512819682052476574090321) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP1 = N3.frac (133786702312546527433225) (3360822463865304529850889) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11295127633621656172265795512819682052476574090321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133786702312546527433225 : Int) * (133786702312546527433225 : Int) * (11295127633621656172265795512819682052476574090321 : Int) = (17898881715665942351372727758467667506833900625 : Int) * 3360822463865304529850889 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP1 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (17898881715665942351372727758467667506833900625) (11295127633621656172265795512819682052476574090321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11295127633621656172265795512819682052476574090321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11295127633621656172265795512819682052476574090321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17898881715665942351372727758467667506833900625 : Int) * 11295127633621656172265795512819682052476574090321 = (17898881715665942351372727758467667506833900625 : Int) * 11295127633621656172265795512819682052476574090321 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP1 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 1 q11EdgeS002G001082P08LogP1 q11EdgeS002G001082P08LogP2 q11EdgeS002G001082P08LogP1_exact hBridge19
theorem q11EdgeS002G001082P08LogP3_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P08LogP3 := by
  have hBridge1 : q11EdgeS002G001082P08LogP3 = N3.frac (2394632359821281486081717224922379427970884330628328411854995973265625) (37960918683301421213630254781436086358275033902490229349331556014948145369) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP2 = N3.frac (17898881715665942351372727758467667506833900625) (11295127633621656172265795512819682052476574090321) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (11295127633621656172265795512819682052476574090321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37960918683301421213630254781436086358275033902490229349331556014948145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17898881715665942351372727758467667506833900625 : Int) * (133786702312546527433225 : Int) * (37960918683301421213630254781436086358275033902490229349331556014948145369 : Int) = (2394632359821281486081717224922379427970884330628328411854995973265625 : Int) * 11295127633621656172265795512819682052476574090321 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP2 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (2394632359821281486081717224922379427970884330628328411854995973265625) (37960918683301421213630254781436086358275033902490229349331556014948145369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37960918683301421213630254781436086358275033902490229349331556014948145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37960918683301421213630254781436086358275033902490229349331556014948145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2394632359821281486081717224922379427970884330628328411854995973265625 : Int) * 37960918683301421213630254781436086358275033902490229349331556014948145369 = (2394632359821281486081717224922379427970884330628328411854995973265625 : Int) * 37960918683301421213630254781436086358275033902490229349331556014948145369 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP2 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 2 q11EdgeS002G001082P08LogP2 q11EdgeS002G001082P08LogP3 q11EdgeS002G001082P08LogP2_exact hBridge19
theorem q11EdgeS002G001082P08LogP4_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P08LogP4 := by
  have hBridge1 : q11EdgeS002G001082P08LogP4 = N3.frac (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625) (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP3 = N3.frac (2394632359821281486081717224922379427970884330628328411854995973265625) (37960918683301421213630254781436086358275033902490229349331556014948145369) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (37960918683301421213630254781436086358275033902490229349331556014948145369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2394632359821281486081717224922379427970884330628328411854995973265625 : Int) * (133786702312546527433225 : Int) * (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 : Int) = (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625 : Int) * 37960918683301421213630254781436086358275033902490229349331556014948145369 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP3 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625) (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625 : Int) * 127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 = (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625 : Int) * 127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP3 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 3 q11EdgeS002G001082P08LogP3 q11EdgeS002G001082P08LogP4 q11EdgeS002G001082P08LogP3_exact hBridge19
theorem q11EdgeS002G001082P08LogP5_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P08LogP5 := by
  have hBridge1 : q11EdgeS002G001082P08LogP5 = N3.frac (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625) (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP4 = N3.frac (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625) (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (320369966671400587977902323266771578314190646173786028334267750563650333987786572752375390625 : Int) * (133786702312546527433225 : Int) * (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 : Int) = (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625 : Int) * 127579908259803554308555246631670153420543784382147587984014992646261818039499824100949288665883041 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP4 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625) (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625 : Int) * 428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 = (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625 : Int) * 428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP4 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 4 q11EdgeS002G001082P08LogP4 q11EdgeS002G001082P08LogP5 q11EdgeS002G001082P08LogP4_exact hBridge19
theorem q11EdgeS002G001082P08LogP6_exact : (q11EdgeS002G001082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P08LogP6 := by
  have hBridge1 : q11EdgeS002G001082P08LogP6 = N3.frac (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625) (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161) := rfl
  have hBridge2 : q11EdgeS002G001082P08LogP5 = N3.frac (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625) (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449) := rfl
  have hBridge3 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hInt4 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge8 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge10 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge9.trans hBridge8
  have hInt11 : (428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42861241360947122963468683517468079258977771652495669877188140218506851917308824416633535850527066070759937978515625 : Int) * (133786702312546527433225 : Int) * (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 : Int) = (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625 : Int) * 428773421617422497822601770708988443701568280066646753320471326992471862779212209270157319751237764434899585445217243873449 * 3360822463865304529850889 := rfl
  have hBridge15 : (q11EdgeS002G001082P08LogP5 * (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625) (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625 : Int) * 1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 = (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625 : Int) * 1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 := rfl
  have hBridge19 : (q11EdgeS002G001082P08LogP5 * (q11EdgeS002G001082P08LogY ^ 2)) = q11EdgeS002G001082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08LogY ^ 2) 5 q11EdgeS002G001082P08LogP5 q11EdgeS002G001082P08LogP6 q11EdgeS002G001082P08LogP5_exact hBridge19
def q11EdgeS002G001082P08LogPositive : QI := ⟨((79353018605 : Rat) / 274877906944), ((317412078059 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P08LogPositive_exact : logPos q11EdgeS002G001082P08LogArgument q11EdgeS002G001082P08LogK = q11EdgeS002G001082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082P08LogArgument q11EdgeS002G001082P08LogK q11EdgeS002G001082P08LogDown q11EdgeS002G001082P08LogUp q11EdgeS002G001082P08LogY q11EdgeS002G001082P08LogH0 q11EdgeS002G001082P08LogP6 q11EdgeS002G001082P08LogPositive
    q11EdgeS002G001082P08LogDown_exact q11EdgeS002G001082P08LogUp_exact q11EdgeS002G001082P08LogY_exact q11EdgeS002G001082P08LogH0_exact q11EdgeS002G001082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08LogDown = N3.frac (733742981891) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082P08LogUp = N3.frac (183435745473) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G001082P08LogY = N3.frac (-365768645885) (1833254609667) := rfl
  have hBridge7 : q11EdgeS002G001082P08LogH0 = N3.frac (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116) (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191) := rfl
  have hBridge8 : q11EdgeS002G001082P08LogP6 = N3.frac (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625) (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733742981891 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733742981890 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833254609667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833254609666 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365768645885 : Int) * 1 < (0 : Int) * 1833254609667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365768645884 rfl
  have hBridge16 : q11EdgeS002G001082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G001082P08LogY) = N3.frac (365768645885) (1833254609667) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365768645885) (1833254609667))
  have hInt18 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365768645885 : Int) * (11154805176980123037835754820163296105768451432886759908882354484300701950839464476887427711238652651389688117096890160940116 : Int) * (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) = (-4080077984695007377109876661607990511185220217960378128417004783493225243713528760729674313520586776370671186043004831511645947894822660 : Int) * 1833254609667 * 11005184488180510777446778781530703388340252521710600001892097392806777811333113371267371206948435953829089359760575926085191 := rfl
  have hBridge22 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0) = N3.frac (-4080077984695007377109876661607990511185220217960378128417004783493225243713528760729674313520586776370671186043004831511645947894822660) (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4080077984695007377109876661607990511185220217960378128417004783493225243713528760729674313520586776370671186043004831511645947894822660 : Int) * (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) = (-8160155969390014754219753323215981022370440435920756256834009566986450487427057521459348627041173552741342372086009663023291895789645320 : Int) * 1 * 20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) = N3.frac (-8160155969390014754219753323215981022370440435920756256834009566986450487427057521459348627041173552741342372086009663023291895789645320) (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2641777360076116167164196164732858468499643754162573361139742256309807456640078339160150317721661048522096576526186291378664849912455528638041658490559255538387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365768645885 : Int) * (5734264138703239326512279649554215966828752383305830479306963940153697415847294072819269883788509251051359924630295388644183339726806640625 : Int) * (2641777360076116167164196164732858468499643754162573361139742256309807456640078339160150317721661048522096576526186291378664849912455528638041658490559255538387 : Int) = (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 1833254609667 * 1441031347280222906848989400721360760107324583396690570662653463252696285271158381080217798345737461623635110480838656213052764357375377972756146161 := rfl
  have hBridge32 : ((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) = N3.frac (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125) (2641777360076116167164196164732858468499643754162573361139742256309807456640078339160150317721661048522096576526186291378664849912455528638041658490559255538387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833254609667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365768645885 : Int) * (-365768645885 : Int) * (3360822463865304529850889 : Int) = (133786702312546527433225 : Int) * 1833254609667 * 1833254609667 := rfl
  have hBridge37 : (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) = N3.frac (133786702312546527433225) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G001082P08LogY ^ 2) = (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogY) := pow_two q11EdgeS002G001082P08LogY
  have hBridge39 : (q11EdgeS002G001082P08LogY ^ 2) = N3.frac (133786702312546527433225) (3360822463865304529850889) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3360822463865304529850889 - (133786702312546527433225 : Int) * 1) * (3360822463865304529850889 : Int) = (3227035761552758002417664 : Int) * 1 * 3360822463865304529850889 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2)) = N3.frac (3227035761552758002417664) (3360822463865304529850889) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2641777360076116167164196164732858468499643754162573361139742256309807456640078339160150317721661048522096576526186291378664849912455528638041658490559255538387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3360822463865304529850889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2536614208779501473022607415174723142100678790337849373009724329743107537538131598357856110028544480916514791970962497901504356254649433723285237771047075315712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3227035761552758002417664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 3360822463865304529850889 * (2536614208779501473022607415174723142100678790337849373009724329743107537538131598357856110028544480916514791970962497901504356254649433723285237771047075315712 : Int) = (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 2641777360076116167164196164732858468499643754162573361139742256309807456640078339160150317721661048522096576526186291378664849912455528638041658490559255538387 * (3227035761552758002417664 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))) = N3.frac (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125) (2536614208779501473022607415174723142100678790337849373009724329743107537538131598357856110028544480916514791970962497901504356254649433723285237771047075315712) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2536614208779501473022607415174723142100678790337849373009724329743107537538131598357856110028544480916514791970962497901504356254649433723285237771047075315712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * (1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 : Int) = (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 1 * 2536614208779501473022607415174723142100678790337849373009724329743107537538131598357856110028544480916514791970962497901504356254649433723285237771047075315712 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2)))) = N3.frac (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125) (1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G001082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G001082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G001082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G001082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183435745473 : Int) * 1099511627776 - (733742981891 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733742981891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733742981891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733742981891 : Int) = (1 : Int) * 1099511627776 * (733742981891 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) / q11EdgeS002G001082P08LogDown) = N3.frac (1) (733742981891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8160155969390014754219753323215981022370440435920756256834009566986450487427057521459348627041173552741342372086009663023291895789645320 : Int) * 1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 - (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397) * (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) = (-39499672861105565967212830546317002843725745510774196733154102366742651111122186565489531287514493936108570972317348421161096299952166504757514188403075760414345 : Int) * 20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 * 1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) = N3.frac (-39499672861105565967212830546317002843725745510774196733154102366742651111122186565489531287514493936108570972317348421161096299952166504757514188403075760414345) (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G001082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39499672861105565967212830546317002843725745510774196733154102366742651111122186565489531287514493936108570972317348421161096299952166504757514188403075760414345 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) * (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Int) = (13443391865621108433033273130309980949211822674086769476499853174661871437154360418024564797126762730723070688453191429205578351187572926554431283446591863370704160036915046627 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogK : Rat) * L2.lo)) = N3.frac (13443391865621108433033273130309980949211822674086769476499853174661871437154360418024564797126762730723070688453191429205578351187572926554431283446591863370704160036915046627) (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8160155969390014754219753323215981022370440435920756256834009566986450487427057521459348627041173552741342372086009663023291895789645320 : Int) * 1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 + (2097414029160399668321475907241887918079798836925740094241468713640542082570488492956490929727684342479851432219778803551942746253550990776632080078125 : Int) * 20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397) * (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) = (-39499672538103805476511281624809713128475006126485175846590127853556469210478705849634303372214890758045182230420227859315160552952983581710661608801735428383095 : Int) * 20175305193192685460344881142001567508967663955672778449605066467301937830067483322354623055087449632733096048257937555950423870094141397 * 1268307104389750736511303707587361571050339395168924686504862164871553768769065799178928055014272240458257395985481248950752178127324716861642618885523537657856 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) = N3.frac (-39499672538103805476511281624809713128475006126485175846590127853556469210478705849634303372214890758045182230420227859315160552952983581710661608801735428383095) (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733742981891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39499672538103805476511281624809713128475006126485175846590127853556469210478705849634303372214890758045182230420227859315160552952983581710661608801735428383095 : Int) * 733742981891 + (1 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) * (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) = (-39499672537970707580588212370340189719498257790718004308550628215102441929183906884379803461032751573298673631237939180468551125125449899965675358959075968524663 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 * 733742981891 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) / q11EdgeS002G001082P08LogDown)) = N3.frac (-39499672537970707580588212370340189719498257790718004308550628215102441929183906884379803461032751573298673631237939180468551125125449899965675358959075968524663) (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G001082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39499672537970707580588212370340189719498257790718004308550628215102441929183906884379803461032751573298673631237939180468551125125449899965675358959075968524663 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912) * (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Int) = (13443392019703816022527157132525759267110982155869882605912671265610079474911830581276840963411781856349956484673736341166099569638881492152464591075129897374929166929207695133 : Int) * 97659647038010806711370385484226840970876133428007200860874386695109640195218066536777460236098962515285819490882056169207917715804003198346481654185312399654912 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) / q11EdgeS002G001082P08LogDown)) + ((q11EdgeS002G001082P08LogK : Rat) * L2.hi)) = N3.frac (13443392019703816022527157132525759267110982155869882605912671265610079474911830581276840963411781856349956484673736341166099569638881492152464591075129897374929166929207695133) (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317412074420 : Int) * 46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 ≤ (13443391865621108433033273130309980949211822674086769476499853174661871437154360418024564797126762730723070688453191429205578351187572926554431283446591863370704160036915046627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1265101698023247759211194498718200216282452193659351695422163404667916865146810552146794143173842938705229539909752819568379095387806466298271766444229593523271166279708311552 rfl
  have hInt115 : (13443391865621108433033273130309980949211822674086769476499853174661871437154360418024564797126762730723070688453191429205578351187572926554431283446591863370704160036915046627 : Int) * 1099511627776 < ((317412074420 : Int)+1) * 46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45302646866702059090921931514192090011071661112389614169176295216886286261387683150158742239548516964289793944740885841438509158684384389846862994500762662476728833720291688447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogK : Rat) * L2.lo))) = N3.frac (317412074420) 1099511627776 := root129_rdn_cert (317412074420 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317412078059 : Int)-1) * 46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 < (13443392019703816022527157132525759267110982155869882605912671265610079474911830581276840963411781856349956484673736341166099569638881492152464591075129897374929166929207695133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3524457085206522247694768635154391539593580696966498544074729095479830433921347293735663380537954074914957224313600425294077538702748785217223567674678855032780233669982814207 rfl
  have hInt119 : (13443392019703816022527157132525759267110982155869882605912671265610079474911830581276840963411781856349956484673736341166099569638881492152464591075129897374929166929207695133 : Int) * 1099511627776 ≤ (317412078059 : Int) * 46567748564725306850133126012910290227354113306048965864598458621554203126534493702305536382722359902995023484650638661006888254072190856145134760944992256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43043291479518784602438357377755898687760532609082467320523729526074372692613146408569873002184405828080066260337038235712810715369442070927911193270313400967219766330017185792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) / q11EdgeS002G001082P08LogDown)) + ((q11EdgeS002G001082P08LogK : Rat) * L2.hi))) = N3.frac (317412078059) 1099511627776 := root129_rup_cert (317412078059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G001082P08LogPositive.lo = N3.frac (79353018605) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G001082P08LogPositive.hi = N3.frac (317412078059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317412074420 : Int) * 274877906944 = (79353018605 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogK : Rat) * L2.lo))) = q11EdgeS002G001082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317412078059 : Int) * 1099511627776 = (317412078059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G001082P08LogY * q11EdgeS002G001082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G001082P08LogY) * q11EdgeS002G001082P08LogP6) / ((1 : Rat) - (q11EdgeS002G001082P08LogY ^ 2))))) + ((q11EdgeS002G001082P08LogUp - q11EdgeS002G001082P08LogDown) / q11EdgeS002G001082P08LogDown)) + ((q11EdgeS002G001082P08LogK : Rat) * L2.hi))) = q11EdgeS002G001082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G001082P08LogValue : QI := ⟨((79353018605 : Rat) / 274877906944), ((317412078059 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082P08LogValue_exact : logI q11EdgeS002G001082P08LogArgument = q11EdgeS002G001082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082P08LogArgument q11EdgeS002G001082P08LogK q11EdgeS002G001082P08LogPositive q11EdgeS002G001082P08LogValue q11EdgeS002G001082P08LogK_exact q11EdgeS002G001082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08LogArgument = N3.frac (33628719557937938366244652723034701463912561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (33628719557937938366244652723034701463912561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33628719557937938366244652723034701463912560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P08LogPositive.lo = N3.frac (79353018605) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G001082P08LogPositive.hi = N3.frac (317412078059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082P08LogValue.lo = N3.frac (79353018605) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G001082P08LogValue.hi = N3.frac (317412078059) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79353018605 : Int) * 274877906944 = (79353018605 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G001082P08LogPositive.lo = q11EdgeS002G001082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317412078059 : Int) * 1099511627776 = (317412078059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082P08LogPositive.hi = q11EdgeS002G001082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082P08AtanMagnitude : Rat := ((822081774129464268833 : Rat) / 102381423050000000000)
def q11EdgeS002G001082P08AtanReduced : Rat := ((102381423050000000000 : Rat) / 822081774129464268833)
def q11EdgeS002G001082P08AtanRatio : Rat := ((102381423050000000000 : Rat) / 822081774129464268833)
def q11EdgeS002G001082P08AtanDown : Rat := ((136932320669 : Rat) / 1099511627776)
def q11EdgeS002G001082P08AtanUp : Rat := ((68466160335 : Rat) / 549755813888)
def q11EdgeS002G001082P08AtanIndex : Nat := 0
theorem q11EdgeS002G001082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082P08AtanArgument = q11EdgeS002G001082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082P08AtanArgument = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt5 : (0 : Int) * 102381423050000000000 ≤ (822081774129464268833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822081774129464268833 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082P08AtanMagnitude = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hInt8 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (822081774129464268833 : Int) * 102381423050000000000 = (822081774129464268833 : Int) * 102381423050000000000 := rfl
  have hBridge11 : q11EdgeS002G001082P08AtanArgument = q11EdgeS002G001082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082P08AtanMagnitude = q11EdgeS002G001082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G001082P08AtanMagnitude = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt5 : (1 : Int) * 102381423050000000000 < (822081774129464268833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719700351079464268832 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (102381423050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 102381423050000000000 * (822081774129464268833 : Int) = (102381423050000000000 : Int) * 1 * (822081774129464268833 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082P08AtanMagnitude) = N3.frac (102381423050000000000) (822081774129464268833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082P08AtanReduced = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hInt14 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (102381423050000000000 : Int) * 822081774129464268833 = (102381423050000000000 : Int) * 822081774129464268833 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082P08AtanMagnitude) = q11EdgeS002G001082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082P08AtanIndex_exact : atIdx q11EdgeS002G001082P08AtanReduced = q11EdgeS002G001082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G001082P08AtanReduced = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (822081774129464268833 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 822081774129464268832 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (102381423050000000000 : Int) * 8 < (1 : Int) * 822081774129464268833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3030389729464268832 rfl
  have hBridge13 : q11EdgeS002G001082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082P08AtanIndex]
theorem q11EdgeS002G001082P08AtanRatio_exact : (q11EdgeS002G001082P08AtanReduced - (q11EdgeS002G001082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082P08AtanReduced * ((q11EdgeS002G001082P08AtanIndex : Rat) / 4)) = q11EdgeS002G001082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G001082P08AtanReduced = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((102381423050000000000 : Int) * 1 - (0 : Int) * 822081774129464268833) * (822081774129464268833 : Int) = (102381423050000000000 : Int) * 822081774129464268833 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082P08AtanReduced - ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (102381423050000000000) (822081774129464268833) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102381423050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 822081774129464268833 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082P08AtanReduced * ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082P08AtanReduced * ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (102381423050000000000 : Int) * 1 * (822081774129464268833 : Int) = (102381423050000000000 : Int) * 822081774129464268833 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P08AtanReduced - ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P08AtanReduced * ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (102381423050000000000) (822081774129464268833) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082P08AtanRatio = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hInt35 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (822081774129464268833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (102381423050000000000 : Int) * 822081774129464268833 = (102381423050000000000 : Int) * 822081774129464268833 := rfl
  have hBridge38 : ((q11EdgeS002G001082P08AtanReduced - ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082P08AtanReduced * ((q11EdgeS002G001082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082P08AtanDown_exact : rdn q11EdgeS002G001082P08AtanRatio = q11EdgeS002G001082P08AtanDown := by
  have hBridge1 : q11EdgeS002G001082P08AtanRatio = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hInt2 : 0 < (822081774129464268833 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (136932320669 : Int) * 822081774129464268833 ≤ (102381423050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 492557055782021590723 rfl
  have hInt4 : (102381423050000000000 : Int) * 1099511627776 < ((136932320669 : Int)+1) * 822081774129464268833 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329524718347442678109 rfl
  have hBridge5 : (rdn q11EdgeS002G001082P08AtanRatio) = N3.frac (136932320669) 1099511627776 := root129_rdn_cert (136932320669 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136932320669 : Int) * 1099511627776 = (136932320669 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082P08AtanRatio) = q11EdgeS002G001082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082P08AtanUp_exact : rup q11EdgeS002G001082P08AtanRatio = q11EdgeS002G001082P08AtanUp := by
  have hBridge1 : q11EdgeS002G001082P08AtanRatio = N3.frac (102381423050000000000) (822081774129464268833) := rfl
  have hInt2 : 0 < (822081774129464268833 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((136932320670 : Int)-1) * 822081774129464268833 < (102381423050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 492557055782021590722 rfl
  have hInt4 : (102381423050000000000 : Int) * 1099511627776 ≤ (136932320670 : Int) * 822081774129464268833 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 329524718347442678110 rfl
  have hBridge5 : (rup q11EdgeS002G001082P08AtanRatio) = N3.frac (136932320670) 1099511627776 := root129_rup_cert (136932320670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082P08AtanUp = N3.frac (68466160335) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (136932320670 : Int) * 549755813888 = (68466160335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082P08AtanRatio) = q11EdgeS002G001082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082P08AtanH0 : Rat := ((8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G001082P08AtanH1 : Rat := ((2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G001082P08AtanH2 : Rat := ((1211021682181221151361910766639089465574909785813715660541936520157422152893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G001082P08AtanH3 : Rat := ((142965382107538128400108169332883856347439888235375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G001082P08AtanH4 : Rat := ((13129429871766740320299887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082P08AtanP1 : Rat := ((18750460443797844607561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082P08AtanP2 : Rat := ((351579766854427663757103334436860166098368721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082P08AtanP3 : Rat := ((6592282511243614469794829547427294398239773586092789671728522499481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082P08AtanP4 : Rat := ((123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082P08AtanP5 : Rat := ((2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082P08AtanP6 : Rat := ((43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082P08AtanH6_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 6 0 = q11EdgeS002G001082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082P08AtanH5_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 5 1 = q11EdgeS002G001082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18750460443797844607561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH6)) = q11EdgeS002G001082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 5 0 q11EdgeS002G001082P08AtanH6 q11EdgeS002G001082P08AtanH5 q11EdgeS002G001082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e4ebfd68f57829b0 : q11EdgeS002G001082P08AtanH4 = N3.frac (13129429871766740320299887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanH4_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 4 2 = q11EdgeS002G001082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH4 = N3.frac (13129429871766740320299887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4ebfd68f57829b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18750460443797844607561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18750460443797844607561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH5) = N3.frac (-18750460443797844607561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18750460443797844607561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13129429871766740320299887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH5)) = N3.frac (13129429871766740320299887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13129429871766740320299887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13129429871766740320299887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH5)) = q11EdgeS002G001082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 4 1 q11EdgeS002G001082P08AtanH5 q11EdgeS002G001082P08AtanH4 q11EdgeS002G001082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_191e861c0bb9e61b : q11EdgeS002G001082P08AtanH3 = N3.frac (142965382107538128400108169332883856347439888235375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanH3_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 3 3 = q11EdgeS002G001082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH3 = N3.frac (142965382107538128400108169332883856347439888235375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_191e861c0bb9e61b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH4 = N3.frac (13129429871766740320299887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e4ebfd68f57829b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18750460443797844607561 : Int) * (13129429871766740320299887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-246182855460180071722375586575451799785347645607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH4) = N3.frac (-246182855460180071722375586575451799785347645607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-246182855460180071722375586575451799785347645607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142965382107538128400108169332883856347439888235375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH4)) = N3.frac (142965382107538128400108169332883856347439888235375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142965382107538128400108169332883856347439888235375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142965382107538128400108169332883856347439888235375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH4)) = q11EdgeS002G001082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 3 2 q11EdgeS002G001082P08AtanH4 q11EdgeS002G001082P08AtanH3 q11EdgeS002G001082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_61f3d658af59fe49 : q11EdgeS002G001082P08AtanH2 = N3.frac (1211021682181221151361910766639089465574909785813715660541936520157422152893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanH2_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 2 4 = q11EdgeS002G001082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH2 = N3.frac (1211021682181221151361910766639089465574909785813715660541936520157422152893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61f3d658af59fe49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH3 = N3.frac (142965382107538128400108169332883856347439888235375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_191e861c0bb9e61b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-18750460443797844607561 : Int) * (142965382107538128400108169332883856347439888235375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2680666742039837807862880275150613178707310944217655487267315467672670375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH3) = N3.frac (-2680666742039837807862880275150613178707310944217655487267315467672670375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2680666742039837807862880275150613178707310944217655487267315467672670375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1211021682181221151361910766639089465574909785813715660541936520157422152893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH3)) = N3.frac (1211021682181221151361910766639089465574909785813715660541936520157422152893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1211021682181221151361910766639089465574909785813715660541936520157422152893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1211021682181221151361910766639089465574909785813715660541936520157422152893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH3)) = q11EdgeS002G001082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 2 3 q11EdgeS002G001082P08AtanH3 q11EdgeS002G001082P08AtanH2 q11EdgeS002G001082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6782f1b6463daa6e : q11EdgeS002G001082P08AtanH1 = N3.frac (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanH1_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 1 5 = q11EdgeS002G001082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH1 = N3.frac (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6782f1b6463daa6e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH2 = N3.frac (1211021682181221151361910766639089465574909785813715660541936520157422152893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61f3d658af59fe49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18750460443797844607561 : Int) * (1211021682181221151361910766639089465574909785813715660541936520157422152893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-22707214148320512274814161862754147358092621177777661177151719200065137446180066955115323325823973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH2) = N3.frac (-22707214148320512274814161862754147358092621177777661177151719200065137446180066955115323325823973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-22707214148320512274814161862754147358092621177777661177151719200065137446180066955115323325823973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH2)) = N3.frac (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH2)) = q11EdgeS002G001082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 1 4 q11EdgeS002G001082P08AtanH2 q11EdgeS002G001082P08AtanH1 q11EdgeS002G001082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7ad95099e201db18 : q11EdgeS002G001082P08AtanH0 = N3.frac (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanH0_exact : hsum (-q11EdgeS002G001082P08AtanDown ^ 2) 0 6 = q11EdgeS002G001082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge8 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (-18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082P08AtanH0 = N3.frac (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ad95099e201db18
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082P08AtanH1 = N3.frac (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6782f1b6463daa6e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-18750460443797844607561 : Int) * (2444357812340330632891435908763078545008031102144156288111681337834598645830459768321405887085921307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-45832834470775604485097359297504115758419944100735846414131278770626876032149935588524010798748483068812220964071543202227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH1) = N3.frac (-45832834470775604485097359297504115758419944100735846414131278770626876032149935588524010798748483068812220964071543202227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-45832834470775604485097359297504115758419944100735846414131278770626876032149935588524010798748483068812220964071543202227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH1)) = N3.frac (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082P08AtanDown ^ 2)) * q11EdgeS002G001082P08AtanH1)) = q11EdgeS002G001082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082P08AtanDown ^ 2) 0 5 q11EdgeS002G001082P08AtanH1 q11EdgeS002G001082P08AtanH0 q11EdgeS002G001082P08AtanH1_exact hBridge33
theorem q11EdgeS002G001082P08AtanP0_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_234a6be102886b85 : q11EdgeS002G001082P08AtanP1 = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP1_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP1 = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_234a6be102886b85
  have hBridge2 : q11EdgeS002G001082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP0 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18750460443797844607561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18750460443797844607561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP0 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 0 q11EdgeS002G001082P08AtanP0 q11EdgeS002G001082P08AtanP1 q11EdgeS002G001082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ec6f33093060af04 : q11EdgeS002G001082P08AtanP2 = N3.frac (351579766854427663757103334436860166098368721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP2_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP2 = N3.frac (351579766854427663757103334436860166098368721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec6f33093060af04
  have hBridge2 : q11EdgeS002G001082P08AtanP1 = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_234a6be102886b85
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18750460443797844607561 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (351579766854427663757103334436860166098368721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP1 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (351579766854427663757103334436860166098368721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (351579766854427663757103334436860166098368721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (351579766854427663757103334436860166098368721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP1 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 1 q11EdgeS002G001082P08AtanP1 q11EdgeS002G001082P08AtanP2 q11EdgeS002G001082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e00ceef400916d2d : q11EdgeS002G001082P08AtanP3 = N3.frac (6592282511243614469794829547427294398239773586092789671728522499481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP3_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP3 = N3.frac (6592282511243614469794829547427294398239773586092789671728522499481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e00ceef400916d2d
  have hBridge2 : q11EdgeS002G001082P08AtanP2 = N3.frac (351579766854427663757103334436860166098368721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ec6f33093060af04
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (351579766854427663757103334436860166098368721 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6592282511243614469794829547427294398239773586092789671728522499481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP2 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (6592282511243614469794829547427294398239773586092789671728522499481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6592282511243614469794829547427294398239773586092789671728522499481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6592282511243614469794829547427294398239773586092789671728522499481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP2 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 2 q11EdgeS002G001082P08AtanP2 q11EdgeS002G001082P08AtanP3 q11EdgeS002G001082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0848881881ec7d8d : q11EdgeS002G001082P08AtanP4 = N3.frac (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP4_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP4 = N3.frac (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0848881881ec7d8d
  have hBridge2 : q11EdgeS002G001082P08AtanP3 = N3.frac (6592282511243614469794829547427294398239773586092789671728522499481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e00ceef400916d2d
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6592282511243614469794829547427294398239773586092789671728522499481 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP3 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP3 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 3 q11EdgeS002G001082P08AtanP3 q11EdgeS002G001082P08AtanP4 q11EdgeS002G001082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_aa1e0ecf37758928 : q11EdgeS002G001082P08AtanP5 = N3.frac (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP5_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP5 = N3.frac (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1e0ecf37758928
  have hBridge2 : q11EdgeS002G001082P08AtanP4 = N3.frac (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0848881881ec7d8d
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123608332461413712905344774911683712901164380391652733473242311984325935580211777271175841 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP4 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP4 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 4 q11EdgeS002G001082P08AtanP4 q11EdgeS002G001082P08AtanP5 q11EdgeS002G001082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_18a3206cf3ef342f : q11EdgeS002G001082P08AtanP6 = N3.frac (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanP6_exact : (q11EdgeS002G001082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G001082P08AtanP6 = N3.frac (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18a3206cf3ef342f
  have hBridge2 : q11EdgeS002G001082P08AtanP5 = N3.frac (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa1e0ecf37758928
  have hBridge3 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (136932320669 : Int) * (136932320669 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18750460443797844607561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082P08AtanDown ^ 2) = (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanDown) := pow_two q11EdgeS002G001082P08AtanDown
  have hBridge10 : (q11EdgeS002G001082P08AtanDown ^ 2) = N3.frac (18750460443797844607561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2317713148341550889193372046206493000359465653527674314236381868434120232015122036542017323041949191339669133801 : Int) * (18750460443797844607561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082P08AtanP5 * (q11EdgeS002G001082P08AtanDown ^ 2)) = N3.frac (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082P08AtanP5 * (q11EdgeS002G001082P08AtanDown ^ 2)) = q11EdgeS002G001082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082P08AtanDown ^ 2) 5 q11EdgeS002G001082P08AtanP5 q11EdgeS002G001082P08AtanP6 q11EdgeS002G001082P08AtanP5_exact hBridge19
def q11EdgeS002G001082P08AtanSeries : QI := ⟨((19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Rat) / (45045 * 2 ^ 520)), ((19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G001082P08AtanShifted : QI := ⟨((19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Rat) / (45045 * 2 ^ 520)), ((19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G001082P08AtanPositive : QI := ⟨((4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G001082P08AtanValue : QI := ⟨((795438965205 : Rat) / 549755813888), ((1590877930413 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_31f5b76ea1bbf586 : q11EdgeS002G001082P08AtanSeries.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_39c9b88d125dbb1f : q11EdgeS002G001082P08AtanSeries.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanSeries_exact : atser q11EdgeS002G001082P08AtanRatio = q11EdgeS002G001082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082P08AtanRatio q11EdgeS002G001082P08AtanDown q11EdgeS002G001082P08AtanUp q11EdgeS002G001082P08AtanH0 q11EdgeS002G001082P08AtanP6 q11EdgeS002G001082P08AtanSeries
    q11EdgeS002G001082P08AtanDown_exact q11EdgeS002G001082P08AtanUp_exact q11EdgeS002G001082P08AtanH0_exact q11EdgeS002G001082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08AtanDown = N3.frac (136932320669) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082P08AtanUp = N3.frac (68466160335) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082P08AtanH0 = N3.frac (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7ad95099e201db18
  have hBridge7 : q11EdgeS002G001082P08AtanP6 = N3.frac (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_18a3206cf3ef342f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (136932320669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136932320669 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (136932320669 : Int) * (8901662993100362658672662571692932028794010628052523625544103391642717134256204803803197138316929102856592269921498521345613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1218925371458589194077558425171090770767642204667082252067703645226511037306431360997317621311436882863697376625477238981906820692375097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) = N3.frac (1218925371458589194077558425171090770767642204667082252067703645226511037306431360997317621311436882863697376625477238981906820692375097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (136932320669 : Int) * (43458188708048415938369333177355411729044432483729691941146875684011347649114884514093091632581209654419971985348624353752043645269361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) = N3.frac (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat)) = N3.frac (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1218925371458589194077558425171090770767642204667082252067703645226511037306431360997317621311436882863697376625477238981906820692375097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) - ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat))) = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1218925371458589194077558425171090770767642204667082252067703645226511037306431360997317621311436882863697376625477238981906820692375097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5950830631864400512450280071597331888264035969811194302001709056790520572523438660304697473150210928582954277095754399765997733748107825332722509 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19156674598635956022735471671282314271420364156086642439768282478386506253349390030305515680388731758238052110127291022664620809061592490905819337309779091981621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) + ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat))) = N3.frac (19156674598635956022735471671282314271420364156086642439768282478386506253349390030305515680388731758238052110127291022664620809061592490905819337309779091981621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68466160335 : Int) * 1099511627776 - (136932320669 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082P08AtanUp - q11EdgeS002G001082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((19156674598635956022735471671282314271420364156086642439768282478386506253349390030305515680388731758238052110127291022664620809061592490905819337309779091981621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) + ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P08AtanUp - q11EdgeS002G001082P08AtanDown)) = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082P08AtanSeries.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f5b76ea1bbf586
  have hBridge52 : q11EdgeS002G001082P08AtanSeries.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c9b88d125dbb1f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) - ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat))) = q11EdgeS002G001082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanH0) + ((q11EdgeS002G001082P08AtanDown * q11EdgeS002G001082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G001082P08AtanUp - q11EdgeS002G001082P08AtanDown)) = q11EdgeS002G001082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_fce69ee436875d43 : q11EdgeS002G001082P08AtanShifted.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7c7f3f40b89b5048 : q11EdgeS002G001082P08AtanShifted.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanShifted_exact : atanS q11EdgeS002G001082P08AtanReduced = q11EdgeS002G001082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082P08AtanReduced q11EdgeS002G001082P08AtanRatio q11EdgeS002G001082P08AtanIndex q11EdgeS002G001082P08AtanSeries q11EdgeS002G001082P08AtanShifted
    q11EdgeS002G001082P08AtanIndex_exact q11EdgeS002G001082P08AtanRatio_exact q11EdgeS002G001082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08AtanSeries.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_31f5b76ea1bbf586
  have hBridge5 : q11EdgeS002G001082P08AtanSeries.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_39c9b88d125dbb1f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082P08AtanSeries.lo) = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082P08AtanSeries.hi) = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082P08AtanShifted.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce69ee436875d43
  have hBridge17 : q11EdgeS002G001082P08AtanShifted.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7f3f40b89b5048
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082P08AtanSeries.lo) = q11EdgeS002G001082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082P08AtanSeries.hi) = q11EdgeS002G001082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5b64d750fcd7e268 : q11EdgeS002G001082P08AtanPositive.lo = N3.frac (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_413e93308adaa4d1 : q11EdgeS002G001082P08AtanPositive.hi = N3.frac (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082P08AtanPositive_exact : atanP q11EdgeS002G001082P08AtanMagnitude = q11EdgeS002G001082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082P08AtanMagnitude q11EdgeS002G001082P08AtanReduced q11EdgeS002G001082P08AtanShifted q11EdgeS002G001082P08AtanPositive
    q11EdgeS002G001082P08AtanReduced_exact q11EdgeS002G001082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08AtanMagnitude = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt7 : (1 : Int) * 102381423050000000000 < (822081774129464268833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 719700351079464268832 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082P08AtanShifted.lo = N3.frac (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fce69ee436875d43
  have hBridge24 : q11EdgeS002G001082P08AtanShifted.hi = N3.frac (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7c7f3f40b89b5048
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19156674598776575186184455541344898318636397332329088043104626103876956978595714900280652022747050946650547105968185426776984570389917944970292878121400932959541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P08AtanShifted.hi) = N3.frac (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (19156674598594716766456651375731033830524194646100972670497490901873634409585831722737928250472820204749121148392211149524347231071214126610944950080223324994251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P08AtanShifted.lo) = N3.frac (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082P08AtanPositive.lo = N3.frac (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b64d750fcd7e268
  have hBridge46 : q11EdgeS002G001082P08AtanPositive.hi = N3.frac (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_413e93308adaa4d1
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082P08AtanShifted.hi) = q11EdgeS002G001082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082P08AtanShifted.lo) = q11EdgeS002G001082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082P08AtanValue_exact : atanI q11EdgeS002G001082P08AtanArgument = q11EdgeS002G001082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082P08AtanArgument q11EdgeS002G001082P08AtanMagnitude q11EdgeS002G001082P08AtanPositive q11EdgeS002G001082P08AtanValue
    q11EdgeS002G001082P08AtanMagnitude_exact q11EdgeS002G001082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08AtanArgument = N3.frac (822081774129464268833) (102381423050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102381423050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102381423049999999999 rfl
  have hInt7 : (0 : Int) * 102381423050000000000 ≤ (822081774129464268833 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 822081774129464268833 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082P08AtanPositive.lo = N3.frac (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5b64d750fcd7e268
  have hBridge10 : q11EdgeS002G001082P08AtanPositive.hi = N3.frac (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_413e93308adaa4d1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1590877930410 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2944155613666135585721430617417690811405164844173655967465125288572298188481149461764557614208611125918096086824222036243160166156437174271719971388075423680112748749737951232 rfl
  have hInt13 : (4266890024639994909329393386420840877630156938375201228724150968663286305848466154109507825458650967561233316211835148553200159605200242457689277075597391199921558989153811807 : Int) * 1099511627776 < ((1590877930410 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4841984987498624973451980454293264826807975106541101380371904945508748699821844729780411967795929259137726906296831729043660265750976330023699117193414719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G001082P08AtanPositive.lo) = N3.frac (1590877930410) 1099511627776 := root129_rdn_cert (1590877930410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1590877930413 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 860007919061192529601999296504600103525069531174090396803637003020712351084007199208130739738084529831305627077868308126691911777486440499928917733087372985878453218101428223 rfl
  have hInt17 : (4266890024643463583426471064950872516245585900891312006889718166171921074323527898681961434048101790087613429910984515472241185151947010579123552281491779370481127256230937249 : Int) * 1099511627776 ≤ (1590877930413 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2088989679592441681092883301367383972706903288106106672041860190497094586096964107286207286438322525345928186652650559845511914644701710101814752772181465414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G001082P08AtanPositive.hi) = N3.frac (1590877930413) 1099511627776 := root129_rup_cert (1590877930413 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082P08AtanValue.lo = N3.frac (795438965205) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G001082P08AtanValue.hi = N3.frac (1590877930413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590877930410 : Int) * 549755813888 = (795438965205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082P08AtanPositive.lo) = q11EdgeS002G001082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590877930413 : Int) * 1099511627776 = (1590877930413 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082P08AtanPositive.hi) = q11EdgeS002G001082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082P08 : EV := ⟨⟨((-425712149711 : Rat) / 549755813888), ((-851424297335 : Rat) / 1099511627776)⟩, ⟨((79353018605 : Rat) / 549755813888), ((317412078059 : Rat) / 2199023255552)⟩, ⟨((795438965205 : Rat) / 549755813888), ((1590877930413 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G001082P08AtU_exact : edge q11EdgeS002G001082P08U q11EdgeS002G001082Y = q11EdgeS002G001082P08 := by
  refine q11Edge082_exact q11EdgeS002G001082P08U q11EdgeS002G001082Y q11EdgeS002G001082P08LogArgument q11EdgeS002G001082P08AtanArgument q11EdgeS002G001082P08LogValue q11EdgeS002G001082P08AtanValue q11EdgeS002G001082P08
    q11EdgeS002G001082P08LogArgument_exact q11EdgeS002G001082P08AtanArgument_exact q11EdgeS002G001082P08LogValue_exact q11EdgeS002G001082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082P08U = N3.frac (5754572418906249881831) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (5754572418906249881831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5754572418906249881831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082P08LogValue.lo = N3.frac (79353018605) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G001082P08LogValue.hi = N3.frac (317412078059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79353018605 : Int) * (549755813888 : Int) = (79353018605 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) = N3.frac (79353018605) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317412078059 : Int) * (2199023255552 : Int) = (317412078059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) = N3.frac (317412078059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082P08AtanValue.lo = N3.frac (795438965205) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G001082P08AtanValue.hi = N3.frac (1590877930413) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79353018605 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470402795283 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470402795283) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2759547868302429451109909135360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5754572418906249881831 : Int) * (-470402795283 : Int) * (2759547868302429451109909135360000 : Int) = (-2706966951511954781932190834203173 : Int) * 5019588331019675845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2706966951511954781932190834203173) (2759547868302429451109909135360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (795438965205 : Int) * (4311793544222546017359233024 : Int) = (890730019452736476291796875 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.lo) = N3.frac (890730019452736476291796875) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2759547868302429451109909135360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2759547868302429451109909135360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2706966951511954781932190834203173 : Int) * 4311793544222546017359233024 + (890730019452736476291796875 : Int) * 2759547868302429451109909135360000) * (2759547868302429451109909135360000 : Int) = (-2136899739062203437105440834203173 : Int) * 2759547868302429451109909135360000 * 4311793544222546017359233024 := rfl
  have hBridge57 : ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.lo)) = N3.frac (-2136899739062203437105440834203173) (2759547868302429451109909135360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317412078059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881611177493 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881611177493) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5754572418906249881831 : Int) * (-1881611177493 : Int) * (11038191473209717804439636541440000 : Int) = (-10827867785106930095328920016829683 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10827867785106930095328920016829683) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (1590877930413 : Int) * (8623587088445092034718466048 : Int) = (1781460038908832343027421875 : Int) * 1003917666203935169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.hi) = N3.frac (1781460038908832343027421875) (8623587088445092034718466048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8623587088445092034718466048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10827867785106930095328920016829683 : Int) * 8623587088445092034718466048 + (1781460038908832343027421875 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (-8547598935303624696253820016829683 : Int) * 11038191473209717804439636541440000 * 8623587088445092034718466048 := rfl
  have hBridge77 : ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.hi)) = N3.frac (-8547598935303624696253820016829683) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2759547868302429451109909135360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-851424299422 : Int) * 2759547868302429451109909135360000 ≤ (-2136899739062203437105440834203173 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 476562982769096535175686627786752 rfl
  have hInt80 : (-2136899739062203437105440834203173 : Int) * 1099511627776 < ((-851424299422 : Int)+1) * 2759547868302429451109909135360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2282984885533332915934222507573247 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.lo))) = N3.frac (-851424299422) 1099511627776 := root129_rdn_cert (-851424299422 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-851424297335 : Int)-1) * 11038191473209717804439636541440000 < (-8547598935303624696253820016829683 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5717747640834987560244775319764991 rfl
  have hInt84 : (-8547598935303624696253820016829683 : Int) * 1099511627776 ≤ (-851424297335 : Int) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5320443832374730244194861221675008 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.hi))) = N3.frac (-851424297335) 1099511627776 := root129_rup_cert (-851424297335 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082P08.g.lo = N3.frac (-425712149711) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-851424299422 : Int) * 549755813888 = (-425712149711 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.lo))) = q11EdgeS002G001082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082P08.g.hi = N3.frac (-851424297335) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-851424297335 : Int) * 1099511627776 = (-851424297335 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082P08AtanValue.hi))) = q11EdgeS002G001082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082P08.l.lo = N3.frac (79353018605) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79353018605 : Int) * 549755813888 = (79353018605 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.lo) = q11EdgeS002G001082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082P08.l.hi = N3.frac (317412078059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317412078059 : Int) * 2199023255552 = (317412078059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082P08LogValue.hi) = q11EdgeS002G001082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082P08.a.lo = N3.frac (795438965205) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (795438965205 : Int) * 549755813888 = (795438965205 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G001082P08AtanValue.lo = q11EdgeS002G001082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082P08.a.hi = N3.frac (1590877930413) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1590877930413 : Int) * 1099511627776 = (1590877930413 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G001082P08AtanValue.hi = q11EdgeS002G001082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082P08_exact : edge (q11EdgeS002G001082X - pinnedEdge 8) q11EdgeS002G001082Y = q11EdgeS002G001082P08 := by
  rw [q11EdgeS002G001082P08U_exact]
  exact q11EdgeS002G001082P08AtU_exact

end Li2Lean.P0.Q11Data
end
