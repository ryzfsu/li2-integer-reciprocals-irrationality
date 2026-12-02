/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G015.Coordinates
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
def q11EdgeS002G015082P06U : Rat := ((7001033986403228746929 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082P06LogArgument : Rat := ((49720392684297463445329337680337931526931041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082P06AtanArgument : Rat := ((7001033986403228746929 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082P06U_exact : q11EdgeS002G015082X - pinnedEdge 6 = q11EdgeS002G015082P06U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 32 - (32 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (7001033986403228746929 : Int) * 5026922286208286605000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G015082X - pinnedEdge 6) = N3.frac (7001033986403228746929) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082P06U = N3.frac (7001033986403228746929) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7001033986403228746929 : Int) * 5026922286208286605000 = (7001033986403228746929 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X - pinnedEdge 6) = q11EdgeS002G015082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082P06LogArgument_exact : q11EdgeS002G015082P06U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082P06LogArgument := by
  have hBridge1 : q11EdgeS002G015082P06U = N3.frac (7001033986403228746929) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7001033986403228746929 : Int) * (7001033986403228746929 : Int) * (25269947671577546949142941369822426025000000 : Int) = (49014476878773084518926837680337931526931041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082P06U * q11EdgeS002G015082P06U) = N3.frac (49014476878773084518926837680337931526931041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06U ^ 2) = (q11EdgeS002G015082P06U * q11EdgeS002G015082P06U) := pow_two q11EdgeS002G015082P06U
  have hBridge8 : (q11EdgeS002G015082P06U ^ 2) = N3.frac (49014476878773084518926837680337931526931041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt10 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168037591690000000 : Int) * (168037591690000000 : Int) * (1010797906863101877965717654792897041 : Int) = (28236632220975157056100000000000000 : Int) * 1005384457241657321 * 1005384457241657321 := rfl
  have hBridge14 : (q11EdgeS002G015082Y * q11EdgeS002G015082Y) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G015082Y ^ 2) = (q11EdgeS002G015082Y * q11EdgeS002G015082Y) := pow_two q11EdgeS002G015082Y
  have hBridge16 : (q11EdgeS002G015082Y ^ 2) = N3.frac (28236632220975157056100000000000000) (1010797906863101877965717654792897041) := hBridge15.trans hBridge14
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1010797906863101877965717654792897041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49014476878773084518926837680337931526931041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082P06U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082P06LogArgument = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 = (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082P06U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082P06AtanArgument_exact : q11EdgeS002G015082P06U / q11EdgeS002G015082Y = q11EdgeS002G015082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G015082P06U = N3.frac (7001033986403228746929) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7001033986403228746929 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (7001033986403228746929 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082P06U / q11EdgeS002G015082Y) = N3.frac (7001033986403228746929) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082P06AtanArgument = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7001033986403228746929 : Int) * 840187958450000000000 = (7001033986403228746929 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082P06U / q11EdgeS002G015082Y) = q11EdgeS002G015082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082P06LogK : Int := 1
def q11EdgeS002G015082P06LogDown : Rat := ((1081683084675 : Rat) / 1099511627776)
def q11EdgeS002G015082P06LogUp : Rat := ((270420771169 : Rat) / 274877906944)
def q11EdgeS002G015082P06LogY : Rat := ((-17828543101 : Rat) / 2181194712451)
theorem q11EdgeS002G015082P06LogK_exact : logRed q11EdgeS002G015082P06LogArgument = q11EdgeS002G015082P06LogK := by
  have hBridge1 : q11EdgeS002G015082P06LogArgument = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9108584725460283408502525046972636091846561 : Int) * 49720392684297463445329337680337931526931041 + (-17921778676948350302466227258913154400477240 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082P06LogArgument.num = (49720392684297463445329337680337931526931041 : Int) ∧ q11EdgeS002G015082P06LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (9108584725460283408502525046972636091846561) (-17921778676948350302466227258913154400477240) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49720392684297463445329337680337931526931041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49720392684297463445329337680337931526931041 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49720392684297463445329337680337931526931041 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49720392684297463445329337680337931526931041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082P06LogArgument / pow2z (1 : Int)) = N3.frac (49720392684297463445329337680337931526931041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50539895343155093898285882739644852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50539895343155093898285882739644852049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49720392684297463445329337680337931526931041 : Int) * 3 ≤ (4 : Int) * 50539895343155093898285882739644852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52998403319727985257155517917565613619206877 rfl
  have hBridge42 : (q11EdgeS002G015082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50539895343155093898285882739644852050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50539895343155093898285882739644852049999999 rfl
  have hInt45 : (2 : Int) * 50539895343155093898285882739644852050000000 ≤ (49720392684297463445329337680337931526931041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48081387366582202539416247561724090480793123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G015082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49720392684297463445329337680337931526931041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G015082P06LogDown_exact : rdn (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK) = q11EdgeS002G015082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogArgument = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49720392684297463445329337680337931526931041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK) = N3.frac (49720392684297463445329337680337931526931041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50539895343155093898285882739644852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1081683084675 : Int) * 50539895343155093898285882739644852050000000 ≤ (49720392684297463445329337680337931526931041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38156492924772920491947563504780737862194816 rfl
  have hInt18 : (49720392684297463445329337680337931526931041 : Int) * 1099511627776 < ((1081683084675 : Int)+1) * 50539895343155093898285882739644852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12383402418382173406338319234864114187805183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK)) = N3.frac (1081683084675) 1099511627776 := root129_rdn_cert (1081683084675 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P06LogDown = N3.frac (1081683084675) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081683084675 : Int) * 1099511627776 = (1081683084675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK)) = q11EdgeS002G015082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P06LogUp_exact : rup (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK) = q11EdgeS002G015082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G015082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G015082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogArgument = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50539895343155093898285882739644852050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49720392684297463445329337680337931526931041 : Int) * 1 * (50539895343155093898285882739644852050000000 : Int) = (49720392684297463445329337680337931526931041 : Int) * 25269947671577546949142941369822426025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK) = N3.frac (49720392684297463445329337680337931526931041) (50539895343155093898285882739644852050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50539895343155093898285882739644852050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1081683084676 : Int)-1) * 50539895343155093898285882739644852050000000 < (49720392684297463445329337680337931526931041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38156492924772920491947563504780737862194815 rfl
  have hInt18 : (49720392684297463445329337680337931526931041 : Int) * 1099511627776 ≤ (1081683084676 : Int) * 50539895343155093898285882739644852050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12383402418382173406338319234864114187805184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK)) = N3.frac (1081683084676) 1099511627776 := root129_rup_cert (1081683084676 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082P06LogUp = N3.frac (270420771169) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1081683084676 : Int) * 274877906944 = (270420771169 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082P06LogArgument / pow2z q11EdgeS002G015082P06LogK)) = q11EdgeS002G015082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082P06LogY_exact : logCoordinate q11EdgeS002G015082P06LogDown = q11EdgeS002G015082P06LogY := by
  have hBridge1 : q11EdgeS002G015082P06LogDown = N3.frac (1081683084675) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1081683084675 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17828543101 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082P06LogDown - (1 : Rat)) = N3.frac (-17828543101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1081683084675 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181194712451 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082P06LogDown + (1 : Rat)) = N3.frac (2181194712451) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17828543101 : Int) * 1099511627776 * (2181194712451 : Int) = (-17828543101 : Int) * 1099511627776 * (2181194712451 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082P06LogDown - (1 : Rat)) / (q11EdgeS002G015082P06LogDown + (1 : Rat))) = N3.frac (-17828543101) (2181194712451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082P06LogDown = ((q11EdgeS002G015082P06LogDown - (1 : Rat)) / (q11EdgeS002G015082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082P06LogDown = N3.frac (-17828543101) (2181194712451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt23 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17828543101 : Int) * 2181194712451 = (-17828543101 : Int) * 2181194712451 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082P06LogDown = q11EdgeS002G015082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082P06LogH0 : Rat := ((8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308 : Rat) / 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465)
def q11EdgeS002G015082P06LogH1 : Rat := ((591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243 : Rat) / 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465)
def q11EdgeS002G015082P06LogH2 : Rat := ((74631226293257965226181210388554006885670854550241423432506123482212193083488 : Rat) / 373138323791048554058088707097569689251584657528499494651537278477422883026465)
def q11EdgeS002G015082P06LogH3 : Rat := ((2240967239062441238868456370402387575743391908583839 : Rat) / 15685955531781107531698520150261413859040640593057093)
def q11EdgeS002G015082P06LogH4 : Rat := ((52336574822408144250967220 : Rat) / 471003426988795856868312699)
def q11EdgeS002G015082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P06LogP1 : Rat := ((317856949104214696201 : Rat) / 4757610373624200574427401)
def q11EdgeS002G015082P06LogP2 : Rat := ((101033040093839331761684204402266723832401 : Rat) / 22634856467216605384846349423176643375239019614801)
def q11EdgeS002G015082P06LogP3 : Rat := ((32114053882951571269610654804045639015475182624514236655408601 : Rat) / 107687827933924546625711026579385191703199035361760315916749575318159562201)
def q11EdgeS002G015082P06LogP4 : Rat := ((10207675190603345927708841566964213928170602789982566765220887290461174676737424801 : Rat) / 512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601)
def q11EdgeS002G015082P06LogP5 : Rat := ((3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001 : Rat) / 2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001)
def q11EdgeS002G015082P06LogP6 : Rat := ((1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201 : Rat) / 11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401)
theorem q11EdgeS002G015082P06LogH6_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 6 0 = q11EdgeS002G015082P06LogH6 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082P06LogH5_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 5 1 = q11EdgeS002G015082P06LogH5 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4757610373624200574427401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH6)) = q11EdgeS002G015082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 5 0 q11EdgeS002G015082P06LogH6 q11EdgeS002G015082P06LogH5 q11EdgeS002G015082P06LogH6_exact hBridge32
theorem q11EdgeS002G015082P06LogH4_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 4 2 = q11EdgeS002G015082P06LogH4 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH4 = N3.frac (52336574822408144250967220) (471003426988795856868312699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52333714109866206318701411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (1 : Int) * (52333714109866206318701411 : Int) = (317856949104214696201 : Int) * 4757610373624200574427401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH5) = N3.frac (317856949104214696201) (52333714109866206318701411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52333714109866206318701411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471003426988795856868312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52333714109866206318701411 + (317856949104214696201 : Int) * 9) * (471003426988795856868312699 : Int) = (52336574822408144250967220 : Int) * 9 * 52333714109866206318701411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH5)) = N3.frac (52336574822408144250967220) (471003426988795856868312699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471003426988795856868312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471003426988795856868312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52336574822408144250967220 : Int) * 471003426988795856868312699 = (52336574822408144250967220 : Int) * 471003426988795856868312699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH5)) = q11EdgeS002G015082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 4 1 q11EdgeS002G015082P06LogH5 q11EdgeS002G015082P06LogH4 q11EdgeS002G015082P06LogH5_exact hBridge32
theorem q11EdgeS002G015082P06LogH3_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 3 3 = q11EdgeS002G015082P06LogH3 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH3 = N3.frac (2240967239062441238868456370402387575743391908583839) (15685955531781107531698520150261413859040640593057093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH4 = N3.frac (52336574822408144250967220) (471003426988795856868312699) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471003426988795856868312699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2240850790254443933099788592894487694148662941865299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (52336574822408144250967220 : Int) * (2240850790254443933099788592894487694148662941865299 : Int) = (16635543999615109809682501128554513532709531220 : Int) * 4757610373624200574427401 * 471003426988795856868312699 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH4) = N3.frac (16635543999615109809682501128554513532709531220) (2240850790254443933099788592894487694148662941865299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2240850790254443933099788592894487694148662941865299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15685955531781107531698520150261413859040640593057093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2240850790254443933099788592894487694148662941865299 + (16635543999615109809682501128554513532709531220 : Int) * 7) * (15685955531781107531698520150261413859040640593057093 : Int) = (2240967239062441238868456370402387575743391908583839 : Int) * 7 * 2240850790254443933099788592894487694148662941865299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH4)) = N3.frac (2240967239062441238868456370402387575743391908583839) (15685955531781107531698520150261413859040640593057093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15685955531781107531698520150261413859040640593057093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15685955531781107531698520150261413859040640593057093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2240967239062441238868456370402387575743391908583839 : Int) * 15685955531781107531698520150261413859040640593057093 = (2240967239062441238868456370402387575743391908583839 : Int) * 15685955531781107531698520150261413859040640593057093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH4)) = q11EdgeS002G015082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 3 2 q11EdgeS002G015082P06LogH4 q11EdgeS002G015082P06LogH3 q11EdgeS002G015082P06LogH4_exact hBridge32
theorem q11EdgeS002G015082P06LogH2_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 2 4 = q11EdgeS002G015082P06LogH2 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH2 = N3.frac (74631226293257965226181210388554006885670854550241423432506123482212193083488) (373138323791048554058088707097569689251584657528499494651537278477422883026465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH3 = N3.frac (2240967239062441238868456370402387575743391908583839) (15685955531781107531698520150261413859040640593057093) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15685955531781107531698520150261413859040640593057093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74627664758209710811617741419513937850316931505699898930307455695484576605293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (2240967239062441238868456370402387575743391908583839 : Int) * (74627664758209710811617741419513937850316931505699898930307455695484576605293 : Int) = (712307009650882912693793808013807070784608908304900439733557345523295639 : Int) * 4757610373624200574427401 * 15685955531781107531698520150261413859040640593057093 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH3) = N3.frac (712307009650882912693793808013807070784608908304900439733557345523295639) (74627664758209710811617741419513937850316931505699898930307455695484576605293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74627664758209710811617741419513937850316931505699898930307455695484576605293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (373138323791048554058088707097569689251584657528499494651537278477422883026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74627664758209710811617741419513937850316931505699898930307455695484576605293 + (712307009650882912693793808013807070784608908304900439733557345523295639 : Int) * 5) * (373138323791048554058088707097569689251584657528499494651537278477422883026465 : Int) = (74631226293257965226181210388554006885670854550241423432506123482212193083488 : Int) * 5 * 74627664758209710811617741419513937850316931505699898930307455695484576605293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH3)) = N3.frac (74631226293257965226181210388554006885670854550241423432506123482212193083488) (373138323791048554058088707097569689251584657528499494651537278477422883026465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (373138323791048554058088707097569689251584657528499494651537278477422883026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (373138323791048554058088707097569689251584657528499494651537278477422883026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74631226293257965226181210388554006885670854550241423432506123482212193083488 : Int) * 373138323791048554058088707097569689251584657528499494651537278477422883026465 = (74631226293257965226181210388554006885670854550241423432506123482212193083488 : Int) * 373138323791048554058088707097569689251584657528499494651537278477422883026465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH3)) = q11EdgeS002G015082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 2 3 q11EdgeS002G015082P06LogH3 q11EdgeS002G015082P06LogH2 q11EdgeS002G015082P06LogH3_exact hBridge32
theorem q11EdgeS002G015082P06LogH1_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 1 5 = q11EdgeS002G015082P06LogH1 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH1 = N3.frac (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243) (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH2 = N3.frac (74631226293257965226181210388554006885670854550241423432506123482212193083488) (373138323791048554058088707097569689251584657528499494651537278477422883026465) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (373138323791048554058088707097569689251584657528499494651537278477422883026465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (74631226293257965226181210388554006885670854550241423432506123482212193083488 : Int) * (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) = (23722053897481226672002016635802778242421950640833956312706972268097651750887333887725655349429088 : Int) * 4757610373624200574427401 * 373138323791048554058088707097569689251584657528499494651537278477422883026465 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH2) = N3.frac (23722053897481226672002016635802778242421950640833956312706972268097651750887333887725655349429088) (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 + (23722053897481226672002016635802778242421950640833956312706972268097651750887333887725655349429088 : Int) * 3) * (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) = (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243 : Int) * 3 * 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH2)) = N3.frac (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243) (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243 : Int) * 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 = (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243 : Int) * 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH2)) = q11EdgeS002G015082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 1 4 q11EdgeS002G015082P06LogH2 q11EdgeS002G015082P06LogH1 q11EdgeS002G015082P06LogH2_exact hBridge32
theorem q11EdgeS002G015082P06LogH0_exact : hsum (q11EdgeS002G015082P06LogY ^ 2) 0 6 = q11EdgeS002G015082P06LogH0 := by
  have hBridge1 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt2 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge6 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge8 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082P06LogH0 = N3.frac (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308) (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082P06LogH1 = N3.frac (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243) (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465) := rfl
  have hInt19 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (317856949104214696201 : Int) * (591772642075576961688226713241003542791551694911737799047683079176572919757031691169163834928450818243 : Int) * (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) = (188099046573483326570878995435216450808737493028810064447885041302713579759306690720143267880220673939538135201764113594843 : Int) * 4757610373624200574427401 * 1775246760065038441384664133673103220039927818883290895274111116612914466315842411505828327819304167465 := rfl
  have hBridge23 : ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH1) = N3.frac (188099046573483326570878995435216450808737493028810064447885041302713579759306690720143267880220673939538135201764113594843) (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 + (188099046573483326570878995435216450808737493028810064447885041302713579759306690720143267880220673939538135201764113594843 : Int) * 1) * (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) = (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308 : Int) * 1 * 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH1)) = N3.frac (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308) (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308 : Int) * 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 = (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308 : Int) * 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082P06LogY ^ 2) * q11EdgeS002G015082P06LogH1)) = q11EdgeS002G015082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 0 5 q11EdgeS002G015082P06LogH1 q11EdgeS002G015082P06LogH0 q11EdgeS002G015082P06LogH1_exact hBridge32
theorem q11EdgeS002G015082P06LogP0_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P06LogP0 := by
  have hBridge1 : q11EdgeS002G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082P06LogP1_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P06LogP1 := by
  have hBridge1 : q11EdgeS002G015082P06LogP1 = N3.frac (317856949104214696201) (4757610373624200574427401) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (317856949104214696201 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 1 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP0 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317856949104214696201 : Int) * 4757610373624200574427401 = (317856949104214696201 : Int) * 4757610373624200574427401 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP0 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 0 q11EdgeS002G015082P06LogP0 q11EdgeS002G015082P06LogP1 q11EdgeS002G015082P06LogP0_exact hBridge19
theorem q11EdgeS002G015082P06LogP2_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P06LogP2 := by
  have hBridge1 : q11EdgeS002G015082P06LogP2 = N3.frac (101033040093839331761684204402266723832401) (22634856467216605384846349423176643375239019614801) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP1 = N3.frac (317856949104214696201) (4757610373624200574427401) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22634856467216605384846349423176643375239019614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317856949104214696201 : Int) * (317856949104214696201 : Int) * (22634856467216605384846349423176643375239019614801 : Int) = (101033040093839331761684204402266723832401 : Int) * 4757610373624200574427401 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP1 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (101033040093839331761684204402266723832401) (22634856467216605384846349423176643375239019614801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22634856467216605384846349423176643375239019614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22634856467216605384846349423176643375239019614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101033040093839331761684204402266723832401 : Int) * 22634856467216605384846349423176643375239019614801 = (101033040093839331761684204402266723832401 : Int) * 22634856467216605384846349423176643375239019614801 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP1 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 1 q11EdgeS002G015082P06LogP1 q11EdgeS002G015082P06LogP2 q11EdgeS002G015082P06LogP1_exact hBridge19
theorem q11EdgeS002G015082P06LogP3_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P06LogP3 := by
  have hBridge1 : q11EdgeS002G015082P06LogP3 = N3.frac (32114053882951571269610654804045639015475182624514236655408601) (107687827933924546625711026579385191703199035361760315916749575318159562201) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP2 = N3.frac (101033040093839331761684204402266723832401) (22634856467216605384846349423176643375239019614801) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (22634856467216605384846349423176643375239019614801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107687827933924546625711026579385191703199035361760315916749575318159562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101033040093839331761684204402266723832401 : Int) * (317856949104214696201 : Int) * (107687827933924546625711026579385191703199035361760315916749575318159562201 : Int) = (32114053882951571269610654804045639015475182624514236655408601 : Int) * 22634856467216605384846349423176643375239019614801 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP2 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (32114053882951571269610654804045639015475182624514236655408601) (107687827933924546625711026579385191703199035361760315916749575318159562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107687827933924546625711026579385191703199035361760315916749575318159562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107687827933924546625711026579385191703199035361760315916749575318159562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32114053882951571269610654804045639015475182624514236655408601 : Int) * 107687827933924546625711026579385191703199035361760315916749575318159562201 = (32114053882951571269610654804045639015475182624514236655408601 : Int) * 107687827933924546625711026579385191703199035361760315916749575318159562201 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP2 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 2 q11EdgeS002G015082P06LogP2 q11EdgeS002G015082P06LogP3 q11EdgeS002G015082P06LogP2_exact hBridge19
theorem q11EdgeS002G015082P06LogP4_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P06LogP4 := by
  have hBridge1 : q11EdgeS002G015082P06LogP4 = N3.frac (10207675190603345927708841566964213928170602789982566765220887290461174676737424801) (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP3 = N3.frac (32114053882951571269610654804045639015475182624514236655408601) (107687827933924546625711026579385191703199035361760315916749575318159562201) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (107687827933924546625711026579385191703199035361760315916749575318159562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32114053882951571269610654804045639015475182624514236655408601 : Int) * (317856949104214696201 : Int) * (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 : Int) = (10207675190603345927708841566964213928170602789982566765220887290461174676737424801 : Int) * 107687827933924546625711026579385191703199035361760315916749575318159562201 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP3 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (10207675190603345927708841566964213928170602789982566765220887290461174676737424801) (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10207675190603345927708841566964213928170602789982566765220887290461174676737424801 : Int) * 512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 = (10207675190603345927708841566964213928170602789982566765220887290461174676737424801 : Int) * 512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP3 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 3 q11EdgeS002G015082P06LogP3 q11EdgeS002G015082P06LogP4 q11EdgeS002G015082P06LogP3_exact hBridge19
theorem q11EdgeS002G015082P06LogP5_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P06LogP5 := by
  have hBridge1 : q11EdgeS002G015082P06LogP5 = N3.frac (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001) (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP4 = N3.frac (10207675190603345927708841566964213928170602789982566765220887290461174676737424801) (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10207675190603345927708841566964213928170602789982566765220887290461174676737424801 : Int) * (317856949104214696201 : Int) * (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 : Int) = (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001 : Int) * 512336727291497385680999749977807567111090279619997372373480841735328850307602427563009618418269601 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP4 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001) (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001 : Int) * 2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 = (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001 : Int) * 2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP4 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 4 q11EdgeS002G015082P06LogP4 q11EdgeS002G015082P06LogP5 q11EdgeS002G015082P06LogP4_exact hBridge19
theorem q11EdgeS002G015082P06LogP6_exact : (q11EdgeS002G015082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P06LogP6 := by
  have hBridge1 : q11EdgeS002G015082P06LogP6 = N3.frac (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201) (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401) := rfl
  have hBridge2 : q11EdgeS002G015082P06LogP5 = N3.frac (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001) (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001) := rfl
  have hBridge3 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hInt4 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge8 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge10 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge9.trans hBridge8
  have hInt11 : (2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3244580493531962774680319406549911663274429306677818640638986746742559847338892485484577256483297881001 : Int) * (317856949104214696201 : Int) * (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 : Int) = (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201 : Int) * 2437498528550701036293913442547516500053065702452121003332286041070656839528607059813042469484474916555233903952537819737001 * 4757610373624200574427401 := rfl
  have hBridge15 : (q11EdgeS002G015082P06LogP5 * (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201) (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201 : Int) * 11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 = (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201 : Int) * 11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 := rfl
  have hBridge19 : (q11EdgeS002G015082P06LogP5 * (q11EdgeS002G015082P06LogY ^ 2)) = q11EdgeS002G015082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06LogY ^ 2) 5 q11EdgeS002G015082P06LogP5 q11EdgeS002G015082P06LogP6 q11EdgeS002G015082P06LogP5_exact hBridge19
def q11EdgeS002G015082P06LogPositive : QI := ⟨((744148715303 : Rat) / 1099511627776), ((744148715305 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P06LogPositive_exact : logPos q11EdgeS002G015082P06LogArgument q11EdgeS002G015082P06LogK = q11EdgeS002G015082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082P06LogArgument q11EdgeS002G015082P06LogK q11EdgeS002G015082P06LogDown q11EdgeS002G015082P06LogUp q11EdgeS002G015082P06LogY q11EdgeS002G015082P06LogH0 q11EdgeS002G015082P06LogP6 q11EdgeS002G015082P06LogPositive
    q11EdgeS002G015082P06LogDown_exact q11EdgeS002G015082P06LogUp_exact q11EdgeS002G015082P06LogY_exact q11EdgeS002G015082P06LogH0_exact q11EdgeS002G015082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06LogDown = N3.frac (1081683084675) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P06LogUp = N3.frac (270420771169) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082P06LogY = N3.frac (-17828543101) (2181194712451) := rfl
  have hBridge7 : q11EdgeS002G015082P06LogH0 = N3.frac (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308) (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465) := rfl
  have hBridge8 : q11EdgeS002G015082P06LogP6 = N3.frac (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201) (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1081683084675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1081683084674 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181194712451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181194712450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17828543101 : Int) * 1 < (0 : Int) * 2181194712451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17828543100 rfl
  have hBridge16 : q11EdgeS002G015082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082P06LogY) = N3.frac (17828543101) (2181194712451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17828543101) (2181194712451))
  have hInt18 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17828543101 : Int) * (8446120500474752574084980957422579889134681396489628086610819017351128662546382768942912300031585806537825015330745309502303308 : Int) * (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) = (-150582023378953817229384778636172711424053468871218204441601147863755064211204669607742436149576171213239460872620178520915399385452878108 : Int) * 2181194712451 * 8445932401428179090758410078427144672683872658996599276546371132309825948966623462252192156763705585863885477195543545388708465 := rfl
  have hBridge22 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0) = N3.frac (-150582023378953817229384778636172711424053468871218204441601147863755064211204669607742436149576171213239460872620178520915399385452878108) (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-150582023378953817229384778636172711424053468871218204441601147863755064211204669607742436149576171213239460872620178520915399385452878108 : Int) * (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) = (-301164046757907634458769557272345422848106937742436408883202295727510128422409339215484872299152342426478921745240357041830798770905756216 : Int) * 1 * 18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) = N3.frac (-301164046757907634458769557272345422848106937742436408883202295727510128422409339215484872299152342426478921745240357041830798770905756216) (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25294591545566214451985917300815316655219176208103677156718814065798359253058278719303759789517732358200919926305517246328707273106270297007727960238432019456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17828543101 : Int) * (1031312456797116891974584922957996039355169102668328018175915667990592557853287335322638131967148554968463872248106264777201 : Int) * (25294591545566214451985917300815316655219176208103677156718814065798359253058278719303759789517732358200919926305517246328707273106270297007727960238432019456851 : Int) = (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 2181194712451 * 11596668285126539888381064354586357823198651157302588162874359106892068834178411338037984513535993453571231140388392800217618591131136169931987964401 := rfl
  have hBridge32 : ((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) = N3.frac (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301) (25294591545566214451985917300815316655219176208103677156718814065798359253058278719303759789517732358200919926305517246328707273106270297007727960238432019456851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181194712451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17828543101 : Int) * (-17828543101 : Int) * (4757610373624200574427401 : Int) = (317856949104214696201 : Int) * 2181194712451 * 2181194712451 := rfl
  have hBridge37 : (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) = N3.frac (317856949104214696201) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082P06LogY ^ 2) = (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogY) := pow_two q11EdgeS002G015082P06LogY
  have hBridge39 : (q11EdgeS002G015082P06LogY ^ 2) = N3.frac (317856949104214696201) (4757610373624200574427401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4757610373624200574427401 - (317856949104214696201 : Int) * 1) * (4757610373624200574427401 : Int) = (4757292516675096359731200 : Int) * 1 * 4757610373624200574427401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2)) = N3.frac (4757292516675096359731200) (4757610373624200574427401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25294591545566214451985917300815316655219176208103677156718814065798359253058278719303759789517732358200919926305517246328707273106270297007727960238432019456851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4757610373624200574427401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25292901608588170941245447370534979776991082227643637942367276457875014632947280188825768374168549119290779482013982142200498872261576718166388946317639627571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4757292516675096359731200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 4757610373624200574427401 * (25292901608588170941245447370534979776991082227643637942367276457875014632947280188825768374168549119290779482013982142200498872261576718166388946317639627571200 : Int) = (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 25294591545566214451985917300815316655219176208103677156718814065798359253058278719303759789517732358200919926305517246328707273106270297007727960238432019456851 * (4757292516675096359731200 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))) = N3.frac (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301) (25292901608588170941245447370534979776991082227643637942367276457875014632947280188825768374168549119290779482013982142200498872261576718166388946317639627571200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25292901608588170941245447370534979776991082227643637942367276457875014632947280188825768374168549119290779482013982142200498872261576718166388946317639627571200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * (12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 : Int) = (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 1 * 25292901608588170941245447370534979776991082227643637942367276457875014632947280188825768374168549119290779482013982142200498872261576718166388946317639627571200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2)))) = N3.frac (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301) (12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G015082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G015082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G015082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((270420771169 : Int) * 1099511627776 - (1081683084675 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1081683084675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1081683084675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1081683084675 : Int) = (1 : Int) * 1099511627776 * (1081683084675 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) / q11EdgeS002G015082P06LogDown) = N3.frac (1) (1081683084675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-301164046757907634458769557272345422848106937742436408883202295727510128422409339215484872299152342426478921745240357041830798770905756216 : Int) * 12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 - (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715) * (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) = (-47757515531099426829271620075722559503660324319114557619564943916072159147182144787285979847033433073914696477667270915327858647439125686948527987512720254214171 : Int) * 18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 * 12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) = N3.frac (-47757515531099426829271620075722559503660324319114557619564943916072159147182144787285979847033433073914696477667270915327858647439125686948527987512720254214171) (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-47757515531099426829271620075722559503660324319114557619564943916072159147182144787285979847033433073914696477667270915327858647439125686948527987512720254214171 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) * (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Int) = (37711224204595215247498447921955088402225395091909358234576058722819627152998810868359091917644646113444355665051340424372560718748591347847496434244813886851486788738025557649 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogK : Rat) * L2.lo)) = N3.frac (37711224204595215247498447921955088402225395091909358234576058722819627152998810868359091917644646113444355665051340424372560718748591347847496434244813886851486788738025557649) (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-301164046757907634458769557272345422848106937742436408883202295727510128422409339215484872299152342426478921745240357041830798770905756216 : Int) * 12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 + (18386798586605598921104048295541396800230924594065780179655223886911485480217169292337093676802433928325125842136720307208446190640301 : Int) * 18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715) * (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) = (-47757515531099426829271611581021612491873622769044245079439622209384996688791701786572544093927141213582483417929992232603383761230986619783746057210580178395109 : Int) * 18422223095713720993595320902524836182687676138865188137193436610306058086198112463343560324216608320111600173857128521382773027337944597715 * 12646450804294085470622723685267489888495541113821818971183638228937507316473640094412884187084274559645389741006991071100249436130788359083194473158819813785600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) = N3.frac (-47757515531099426829271611581021612491873622769044245079439622209384996688791701786572544093927141213582483417929992232603383761230986619783746057210580178395109) (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1081683084675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-47757515531099426829271611581021612491873622769044245079439622209384996688791701786572544093927141213582483417929992232603383761230986619783746057210580178395109 : Int) * 1081683084675 + (1 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) * (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) = (-47757515528398700362175502885266159777720001427778289225831838525898857929380890359384584900088529061101596307788694847918352297096745447296667282186083493044197 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 * 1081683084675 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) / q11EdgeS002G015082P06LogDown)) = N3.frac (-47757515528398700362175502885266159777720001427778289225831838525898857929380890359384584900088529061101596307788694847918352297096745447296667282186083493044197) (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-47757515528398700362175502885266159777720001427778289225831838525898857929380890359384584900088529061101596307788694847918352297096745447296667282186083493044197 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600) * (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Int) = (37711224204646727516900330996262498327107409787317856208170258387650142850480818369175169324280890217345693792513632971420892768700430702879006183181902831708477448896176943471 : Int) * 2921330135791933743713849171296790164242469997292840182343420430884564190105410861809376247216467423278085030172614937424157619746212110948217923299687376984473600 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) / q11EdgeS002G015082P06LogDown)) + ((q11EdgeS002G015082P06LogK : Rat) * L2.hi)) = N3.frac (37711224204646727516900330996262498327107409787317856208170258387650142850480818369175169324280890217345693792513632971420892768700430702879006183181902831708477448896176943471) (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744148715303 : Int) * 55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 ≤ (37711224204595215247498447921955088402225395091909358234576058722819627152998810868359091917644646113444355665051340424372560718748591347847496434244813886851486788738025557649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17109838744289622752483522707539107820253389352416023166351906487023285404529537112052241727792594773124559938996512265729483544893779459348875075066119835105505718942117658624 rfl
  have hInt115 : (37711224204595215247498447921955088402225395091909358234576058722819627152998810868359091917644646113444355665051340424372560718748591347847496434244813886851486788738025557649 : Int) * 1099511627776 < ((744148715303 : Int)+1) * 55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38610111660677375227898427123408580554122335388429469813525955125002246175544980363254769823424816712129442253932086852010339219430639771078255114823547236894494281057882341375 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogK : Rat) * L2.lo))) = N3.frac (744148715303) 1099511627776 := root129_rdn_cert (744148715303 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744148715305 : Int)-1) * 55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 < (37711224204646727516900330996262498327107409787317856208170258387650142850480818369175169324280890217345693792513632971420892768700430702879006183181902831708477448896176943471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18028227519822921723465023202113281940828104821326468936227978570959805518981937398578649576017939918507604211892549536287492436522620053553496463780557046423365539119545450495 rfl
  have hInt119 : (37711224204646727516900330996262498327107409787317856208170258387650142850480818369175169324280890217345693792513632971420892768700430702879006183181902831708477448896176943471 : Int) * 1099511627776 ≤ (744148715305 : Int) * 55719950404966997980381949830947688374375724740845492979877861612025531580074517475307011551217411485254002192928599117739822764324419230427130189889667072000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37691722885144076256916926628834406433547619919519024043649883041065726061092580076728361975199471566746397981036049581452330327801799176873633726109110025576634460880454549504 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) / q11EdgeS002G015082P06LogDown)) + ((q11EdgeS002G015082P06LogK : Rat) * L2.hi))) = N3.frac (744148715305) 1099511627776 := root129_rup_cert (744148715305 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082P06LogPositive.lo = N3.frac (744148715303) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082P06LogPositive.hi = N3.frac (744148715305) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744148715303 : Int) * 1099511627776 = (744148715303 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogK : Rat) * L2.lo))) = q11EdgeS002G015082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744148715305 : Int) * 1099511627776 = (744148715305 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082P06LogY * q11EdgeS002G015082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082P06LogY) * q11EdgeS002G015082P06LogP6) / ((1 : Rat) - (q11EdgeS002G015082P06LogY ^ 2))))) + ((q11EdgeS002G015082P06LogUp - q11EdgeS002G015082P06LogDown) / q11EdgeS002G015082P06LogDown)) + ((q11EdgeS002G015082P06LogK : Rat) * L2.hi))) = q11EdgeS002G015082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082P06LogValue : QI := ⟨((744148715303 : Rat) / 1099511627776), ((744148715305 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G015082P06LogValue_exact : logI q11EdgeS002G015082P06LogArgument = q11EdgeS002G015082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082P06LogArgument q11EdgeS002G015082P06LogK q11EdgeS002G015082P06LogPositive q11EdgeS002G015082P06LogValue q11EdgeS002G015082P06LogK_exact q11EdgeS002G015082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06LogArgument = N3.frac (49720392684297463445329337680337931526931041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (49720392684297463445329337680337931526931041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49720392684297463445329337680337931526931040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P06LogPositive.lo = N3.frac (744148715303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082P06LogPositive.hi = N3.frac (744148715305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G015082P06LogValue.lo = N3.frac (744148715303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082P06LogValue.hi = N3.frac (744148715305) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744148715303 : Int) * 1099511627776 = (744148715303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082P06LogPositive.lo = q11EdgeS002G015082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (744148715305 : Int) * 1099511627776 = (744148715305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G015082P06LogPositive.hi = q11EdgeS002G015082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082P06AtanMagnitude : Rat := ((7001033986403228746929 : Rat) / 840187958450000000000)
def q11EdgeS002G015082P06AtanReduced : Rat := ((840187958450000000000 : Rat) / 7001033986403228746929)
def q11EdgeS002G015082P06AtanRatio : Rat := ((840187958450000000000 : Rat) / 7001033986403228746929)
def q11EdgeS002G015082P06AtanDown : Rat := ((131951427693 : Rat) / 1099511627776)
def q11EdgeS002G015082P06AtanUp : Rat := ((65975713847 : Rat) / 549755813888)
def q11EdgeS002G015082P06AtanIndex : Nat := 0
theorem q11EdgeS002G015082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082P06AtanArgument = q11EdgeS002G015082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082P06AtanArgument = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (7001033986403228746929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7001033986403228746929 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082P06AtanMagnitude = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7001033986403228746929 : Int) * 840187958450000000000 = (7001033986403228746929 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082P06AtanArgument = q11EdgeS002G015082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082P06AtanMagnitude = q11EdgeS002G015082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G015082P06AtanMagnitude = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (7001033986403228746929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6160846027953228746928 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (7001033986403228746929 : Int) = (840187958450000000000 : Int) * 1 * (7001033986403228746929 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082P06AtanMagnitude) = N3.frac (840187958450000000000) (7001033986403228746929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082P06AtanReduced = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hInt14 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 7001033986403228746929 = (840187958450000000000 : Int) * 7001033986403228746929 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082P06AtanMagnitude) = q11EdgeS002G015082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082P06AtanIndex_exact : atIdx q11EdgeS002G015082P06AtanReduced = q11EdgeS002G015082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G015082P06AtanReduced = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7001033986403228746929 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7001033986403228746928 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 7001033986403228746929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279530318803228746928 rfl
  have hBridge13 : q11EdgeS002G015082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082P06AtanIndex]
theorem q11EdgeS002G015082P06AtanRatio_exact : (q11EdgeS002G015082P06AtanReduced - (q11EdgeS002G015082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082P06AtanReduced * ((q11EdgeS002G015082P06AtanIndex : Rat) / 4)) = q11EdgeS002G015082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G015082P06AtanReduced = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 7001033986403228746929) * (7001033986403228746929 : Int) = (840187958450000000000 : Int) * 7001033986403228746929 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082P06AtanReduced - ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (7001033986403228746929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7001033986403228746929 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082P06AtanReduced * ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082P06AtanReduced * ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (7001033986403228746929 : Int) = (840187958450000000000 : Int) * 7001033986403228746929 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P06AtanReduced - ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P06AtanReduced * ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (7001033986403228746929) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082P06AtanRatio = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hInt35 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7001033986403228746929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 7001033986403228746929 = (840187958450000000000 : Int) * 7001033986403228746929 := rfl
  have hBridge38 : ((q11EdgeS002G015082P06AtanReduced - ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082P06AtanReduced * ((q11EdgeS002G015082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082P06AtanDown_exact : rdn q11EdgeS002G015082P06AtanRatio = q11EdgeS002G015082P06AtanDown := by
  have hBridge1 : q11EdgeS002G015082P06AtanRatio = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hInt2 : 0 < (7001033986403228746929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131951427693 : Int) * 7001033986403228746929 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32570765059060695203 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((131951427693 : Int)+1) * 7001033986403228746929 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6968463221344168051725 rfl
  have hBridge5 : (rdn q11EdgeS002G015082P06AtanRatio) = N3.frac (131951427693) 1099511627776 := root129_rdn_cert (131951427693 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131951427693 : Int) * 1099511627776 = (131951427693 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082P06AtanRatio) = q11EdgeS002G015082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082P06AtanUp_exact : rup q11EdgeS002G015082P06AtanRatio = q11EdgeS002G015082P06AtanUp := by
  have hBridge1 : q11EdgeS002G015082P06AtanRatio = N3.frac (840187958450000000000) (7001033986403228746929) := rfl
  have hInt2 : 0 < (7001033986403228746929 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131951427694 : Int)-1) * 7001033986403228746929 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32570765059060695202 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (131951427694 : Int) * 7001033986403228746929 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6968463221344168051726 rfl
  have hBridge5 : (rup q11EdgeS002G015082P06AtanRatio) = N3.frac (131951427694) 1099511627776 := root129_rup_cert (131951427694 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082P06AtanUp = N3.frac (65975713847) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131951427694 : Int) * 549755813888 = (65975713847 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082P06AtanRatio) = q11EdgeS002G015082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082P06AtanH0 : Rat := ((989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G015082P06AtanH1 : Rat := ((815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G015082P06AtanH2 : Rat := ((134663160973376480369895429163338493066559572060990401894336846060154586357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G015082P06AtanH3 : Rat := ((15898555670221923153247987287768050265947260932471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G015082P06AtanH4 : Rat := ((13141483402328931856047695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082P06AtanP1 : Rat := ((17411179270221007302249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082P06AtanP2 : Rat := ((303149163579773728418921670584107380840458001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082P06AtanP3 : Rat := ((5278184432704993510359945461847489483284815356610118123074597344249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082P06AtanP4 : Rat := ((91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082P06AtanP5 : Rat := ((1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082P06AtanP6 : Rat := ((27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082P06AtanH6_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 6 0 = q11EdgeS002G015082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082P06AtanH5_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 5 1 = q11EdgeS002G015082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17411179270221007302249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH6)) = q11EdgeS002G015082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 5 0 q11EdgeS002G015082P06AtanH6 q11EdgeS002G015082P06AtanH5 q11EdgeS002G015082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_46ecf1936266f645 : q11EdgeS002G015082P06AtanH4 = N3.frac (13141483402328931856047695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanH4_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 4 2 = q11EdgeS002G015082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH4 = N3.frac (13141483402328931856047695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46ecf1936266f645
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17411179270221007302249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17411179270221007302249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH5) = N3.frac (-17411179270221007302249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17411179270221007302249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141483402328931856047695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH5)) = N3.frac (13141483402328931856047695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141483402328931856047695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141483402328931856047695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH5)) = q11EdgeS002G015082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 4 1 q11EdgeS002G015082P06AtanH5 q11EdgeS002G015082P06AtanH4 q11EdgeS002G015082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_70026c84982eccb8 : q11EdgeS002G015082P06AtanH3 = N3.frac (15898555670221923153247987287768050265947260932471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanH3_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 3 3 = q11EdgeS002G015082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH3 = N3.frac (15898555670221923153247987287768050265947260932471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70026c84982eccb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH4 = N3.frac (13141483402328931856047695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46ecf1936266f645
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17411179270221007302249 : Int) * (13141483402328931856047695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25423191488286992427506553158723278609713862895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH4) = N3.frac (-25423191488286992427506553158723278609713862895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25423191488286992427506553158723278609713862895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15898555670221923153247987287768050265947260932471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH4)) = N3.frac (15898555670221923153247987287768050265947260932471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15898555670221923153247987287768050265947260932471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15898555670221923153247987287768050265947260932471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH4)) = q11EdgeS002G015082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 3 2 q11EdgeS002G015082P06AtanH4 q11EdgeS002G015082P06AtanH3 q11EdgeS002G015082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6888970c17f6950f : q11EdgeS002G015082P06AtanH2 = N3.frac (134663160973376480369895429163338493066559572060990401894336846060154586357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanH2_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 2 4 = q11EdgeS002G015082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH2 = N3.frac (134663160973376480369895429163338493066559572060990401894336846060154586357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6888970c17f6950f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH3 = N3.frac (15898555670221923153247987287768050265947260932471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_70026c84982eccb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17411179270221007302249 : Int) * (15898555670221923153247987287768050265947260932471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-276812602911822601603695678773246530431337599686451576205366287875427279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH3) = N3.frac (-276812602911822601603695678773246530431337599686451576205366287875427279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-276812602911822601603695678773246530431337599686451576205366287875427279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134663160973376480369895429163338493066559572060990401894336846060154586357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH3)) = N3.frac (134663160973376480369895429163338493066559572060990401894336846060154586357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134663160973376480369895429163338493066559572060990401894336846060154586357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134663160973376480369895429163338493066559572060990401894336846060154586357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH3)) = q11EdgeS002G015082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 2 3 q11EdgeS002G015082P06AtanH3 q11EdgeS002G015082P06AtanH2 q11EdgeS002G015082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6b8c99a5dfde8aa : q11EdgeS002G015082P06AtanH1 = N3.frac (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanH1_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 1 5 = q11EdgeS002G015082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH1 = N3.frac (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b8c99a5dfde8aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH2 = N3.frac (134663160973376480369895429163338493066559572060990401894336846060154586357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6888970c17f6950f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17411179270221007302249 : Int) * (134663160973376480369895429163338493066559572060990401894336846060154586357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2344644436802087138840933985155649908907146270815444583348693826133494392473057188892665070816893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH2) = N3.frac (-2344644436802087138840933985155649908907146270815444583348693826133494392473057188892665070816893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2344644436802087138840933985155649908907146270815444583348693826133494392473057188892665070816893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH2)) = N3.frac (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH2)) = q11EdgeS002G015082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 1 4 q11EdgeS002G015082P06AtanH2 q11EdgeS002G015082P06AtanH1 q11EdgeS002G015082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8536091285911f1f : q11EdgeS002G015082P06AtanH0 = N3.frac (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanH0_exact : hsum (-q11EdgeS002G015082P06AtanDown ^ 2) 0 6 = q11EdgeS002G015082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge8 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (-17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082P06AtanH0 = N3.frac (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8536091285911f1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082P06AtanH1 = N3.frac (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b8c99a5dfde8aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17411179270221007302249 : Int) * (815321075519144120305560554919810614395319802294864982679564937533154111248127440192162408258131081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4731900469551072835657933746243888440494096825050118815932048747347935519181294302704951603649022864817563793143476033723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH1) = N3.frac (-4731900469551072835657933746243888440494096825050118815932048747347935519181294302704951603649022864817563793143476033723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4731900469551072835657933746243888440494096825050118815932048747347935519181294302704951603649022864817563793143476033723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH1)) = N3.frac (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082P06AtanDown ^ 2)) * q11EdgeS002G015082P06AtanH1)) = q11EdgeS002G015082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082P06AtanDown ^ 2) 0 5 q11EdgeS002G015082P06AtanH1 q11EdgeS002G015082P06AtanH0 q11EdgeS002G015082P06AtanH1_exact hBridge33
theorem q11EdgeS002G015082P06AtanP0_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a72709ccc3a61c16 : q11EdgeS002G015082P06AtanP1 = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP1_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP1 = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a72709ccc3a61c16
  have hBridge2 : q11EdgeS002G015082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP0 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17411179270221007302249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17411179270221007302249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP0 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 0 q11EdgeS002G015082P06AtanP0 q11EdgeS002G015082P06AtanP1 q11EdgeS002G015082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_081b3bfa362753b4 : q11EdgeS002G015082P06AtanP2 = N3.frac (303149163579773728418921670584107380840458001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP2_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP2 = N3.frac (303149163579773728418921670584107380840458001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_081b3bfa362753b4
  have hBridge2 : q11EdgeS002G015082P06AtanP1 = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a72709ccc3a61c16
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17411179270221007302249 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (303149163579773728418921670584107380840458001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP1 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (303149163579773728418921670584107380840458001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303149163579773728418921670584107380840458001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (303149163579773728418921670584107380840458001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP1 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 1 q11EdgeS002G015082P06AtanP1 q11EdgeS002G015082P06AtanP2 q11EdgeS002G015082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_829c6e6fdc8c8b37 : q11EdgeS002G015082P06AtanP3 = N3.frac (5278184432704993510359945461847489483284815356610118123074597344249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP3_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP3 = N3.frac (5278184432704993510359945461847489483284815356610118123074597344249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829c6e6fdc8c8b37
  have hBridge2 : q11EdgeS002G015082P06AtanP2 = N3.frac (303149163579773728418921670584107380840458001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_081b3bfa362753b4
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303149163579773728418921670584107380840458001 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5278184432704993510359945461847489483284815356610118123074597344249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP2 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (5278184432704993510359945461847489483284815356610118123074597344249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5278184432704993510359945461847489483284815356610118123074597344249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5278184432704993510359945461847489483284815356610118123074597344249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP2 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 2 q11EdgeS002G015082P06AtanP2 q11EdgeS002G015082P06AtanP3 q11EdgeS002G015082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b7186593a0273901 : q11EdgeS002G015082P06AtanP4 = N3.frac (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP4_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP4 = N3.frac (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7186593a0273901
  have hBridge2 : q11EdgeS002G015082P06AtanP3 = N3.frac (5278184432704993510359945461847489483284815356610118123074597344249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_829c6e6fdc8c8b37
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5278184432704993510359945461847489483284815356610118123074597344249 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP3 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP3 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 3 q11EdgeS002G015082P06AtanP3 q11EdgeS002G015082P06AtanP4 q11EdgeS002G015082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0bcf36663495a32d : q11EdgeS002G015082P06AtanP5 = N3.frac (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP5_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP5 = N3.frac (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bcf36663495a32d
  have hBridge2 : q11EdgeS002G015082P06AtanP4 = N3.frac (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7186593a0273901
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91899415379116410335308411765045288772381272648961922157598227039863182634664411444916001 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP4 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP4 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 4 q11EdgeS002G015082P06AtanP4 q11EdgeS002G015082P06AtanP5 q11EdgeS002G015082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fa6fe9a43370a60c : q11EdgeS002G015082P06AtanP6 = N3.frac (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanP6_exact : (q11EdgeS002G015082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G015082P06AtanP6 = N3.frac (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa6fe9a43370a60c
  have hBridge2 : q11EdgeS002G015082P06AtanP5 = N3.frac (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0bcf36663495a32d
  have hBridge3 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131951427693 : Int) * (131951427693 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17411179270221007302249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082P06AtanDown ^ 2) = (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanDown) := pow_two q11EdgeS002G015082P06AtanDown
  have hBridge10 : (q11EdgeS002G015082P06AtanDown ^ 2) = N3.frac (17411179270221007302249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1600077195994301276418134347401712056080438074590714960177524328031595630700198550932618589227389515447423386249 : Int) * (17411179270221007302249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082P06AtanP5 * (q11EdgeS002G015082P06AtanDown ^ 2)) = N3.frac (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082P06AtanP5 * (q11EdgeS002G015082P06AtanDown ^ 2)) = q11EdgeS002G015082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082P06AtanDown ^ 2) 5 q11EdgeS002G015082P06AtanP5 q11EdgeS002G015082P06AtanP6 q11EdgeS002G015082P06AtanP5_exact hBridge19
def q11EdgeS002G015082P06AtanSeries : QI := ⟨((2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Rat) / (5005 * 2 ^ 520)), ((2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G015082P06AtanShifted : QI := ⟨((2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Rat) / (5005 * 2 ^ 520)), ((2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G015082P06AtanPositive : QI := ⟨((475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Rat) / (95462799072265625 * 2 ^ 520)), ((475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G015082P06AtanValue : QI := ⟨((1595785443393 : Rat) / 1099511627776), ((398946360849 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_6d13932ce5a007dc : q11EdgeS002G015082P06AtanSeries.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b52efae285bad068 : q11EdgeS002G015082P06AtanSeries.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanSeries_exact : atser q11EdgeS002G015082P06AtanRatio = q11EdgeS002G015082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082P06AtanRatio q11EdgeS002G015082P06AtanDown q11EdgeS002G015082P06AtanUp q11EdgeS002G015082P06AtanH0 q11EdgeS002G015082P06AtanP6 q11EdgeS002G015082P06AtanSeries
    q11EdgeS002G015082P06AtanDown_exact q11EdgeS002G015082P06AtanUp_exact q11EdgeS002G015082P06AtanH0_exact q11EdgeS002G015082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06AtanDown = N3.frac (131951427693) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082P06AtanUp = N3.frac (65975713847) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082P06AtanH0 = N3.frac (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8536091285911f1f
  have hBridge7 : q11EdgeS002G015082P06AtanP6 = N3.frac (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fa6fe9a43370a60c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131951427693 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131951427693 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (131951427693 : Int) * (989434302593908734181870947474915683176442633414200933623871803520801398957302565629708509409204042238005157416364308916037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (130557268835694030680640301837193737699928066703916440212443412740976528615927755083011869391975397328051455425386477802880371413612641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) = N3.frac (130557268835694030680640301837193737699928066703916440212443412740976528615927755083011869391975397328051455425386477802880371413612641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131951427693 : Int) * (27859230905649334166582805555834576427157699401030806664929184848317357868131702073657954512222846704955936487601534213023003813374001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) = N3.frac (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat)) = N3.frac (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((130557268835694030680640301837193737699928066703916440212443412740976528615927755083011869391975397328051455425386477802880371413612641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) - ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat))) = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((130557268835694030680640301837193737699928066703916440212443412740976528615927755083011869391975397328051455425386477802880371413612641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3676065292429379022495445484197784785697381454023345895312865813478179019453584915173295744833856041691616558194854232705570546626082759317609693 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2051842692041320840452514625108576884798733331315638502099086982168708434572894219024559059169689985187533498473182692671530438192536136738219156605519386552413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) + ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat))) = N3.frac (2051842692041320840452514625108576884798733331315638502099086982168708434572894219024559059169689985187533498473182692671530438192536136738219156605519386552413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65975713847 : Int) * 1099511627776 - (131951427693 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082P06AtanUp - q11EdgeS002G015082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2051842692041320840452514625108576884798733331315638502099086982168708434572894219024559059169689985187533498473182692671530438192536136738219156605519386552413 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) + ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P06AtanUp - q11EdgeS002G015082P06AtanDown)) = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082P06AtanSeries.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d13932ce5a007dc
  have hBridge52 : q11EdgeS002G015082P06AtanSeries.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b52efae285bad068
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) - ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat))) = q11EdgeS002G015082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanH0) + ((q11EdgeS002G015082P06AtanDown * q11EdgeS002G015082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G015082P06AtanUp - q11EdgeS002G015082P06AtanDown)) = q11EdgeS002G015082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_812c787de6a7b5f8 : q11EdgeS002G015082P06AtanShifted.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8e1bc58cbae00c74 : q11EdgeS002G015082P06AtanShifted.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanShifted_exact : atanS q11EdgeS002G015082P06AtanReduced = q11EdgeS002G015082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082P06AtanReduced q11EdgeS002G015082P06AtanRatio q11EdgeS002G015082P06AtanIndex q11EdgeS002G015082P06AtanSeries q11EdgeS002G015082P06AtanShifted
    q11EdgeS002G015082P06AtanIndex_exact q11EdgeS002G015082P06AtanRatio_exact q11EdgeS002G015082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06AtanSeries.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d13932ce5a007dc
  have hBridge5 : q11EdgeS002G015082P06AtanSeries.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b52efae285bad068
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082P06AtanSeries.lo) = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082P06AtanSeries.hi) = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082P06AtanShifted.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_812c787de6a7b5f8
  have hBridge17 : q11EdgeS002G015082P06AtanShifted.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e1bc58cbae00c74
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082P06AtanSeries.lo) = q11EdgeS002G015082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082P06AtanSeries.hi) = q11EdgeS002G015082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b869b8afa8175c1d : q11EdgeS002G015082P06AtanPositive.lo = N3.frac (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c0c11ce12be69cdb : q11EdgeS002G015082P06AtanPositive.hi = N3.frac (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082P06AtanPositive_exact : atanP q11EdgeS002G015082P06AtanMagnitude = q11EdgeS002G015082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082P06AtanMagnitude q11EdgeS002G015082P06AtanReduced q11EdgeS002G015082P06AtanShifted q11EdgeS002G015082P06AtanPositive
    q11EdgeS002G015082P06AtanReduced_exact q11EdgeS002G015082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06AtanMagnitude = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (7001033986403228746929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6160846027953228746928 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082P06AtanShifted.lo = N3.frac (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_812c787de6a7b5f8
  have hBridge24 : q11EdgeS002G015082P06AtanShifted.hi = N3.frac (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e1bc58cbae00c74
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2051842692056945191946846166226641778933848128675910235803125162778758515155819204577351986098392117233366275788837626461793078340127853856493994473477368883293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P06AtanShifted.hi) = N3.frac (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2051842692038490270177344003261255391775901037030651518379489005829317527896516021179579798785006547464011429321080147921720400433352847417317072880844827088803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P06AtanShifted.lo) = N3.frac (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082P06AtanPositive.lo = N3.frac (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b869b8afa8175c1d
  have hBridge46 : q11EdgeS002G015082P06AtanPositive.hi = N3.frac (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c11ce12be69cdb
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082P06AtanShifted.hi) = q11EdgeS002G015082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082P06AtanShifted.lo) = q11EdgeS002G015082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082P06AtanValue_exact : atanI q11EdgeS002G015082P06AtanArgument = q11EdgeS002G015082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082P06AtanArgument q11EdgeS002G015082P06AtanMagnitude q11EdgeS002G015082P06AtanPositive q11EdgeS002G015082P06AtanValue
    q11EdgeS002G015082P06AtanMagnitude_exact q11EdgeS002G015082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06AtanArgument = N3.frac (7001033986403228746929) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (7001033986403228746929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7001033986403228746929 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082P06AtanPositive.lo = N3.frac (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b869b8afa8175c1d
  have hBridge10 : q11EdgeS002G015082P06AtanPositive.hi = N3.frac (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c0c11ce12be69cdb
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1595785443393 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279548818529440561324575464540958832951752915177307041744688570731525882249017153208234413524161198053641619935781258681504727970683214820642230096023156728901416527748661248 rfl
  have hInt13 : (475561383764710815346848678638216875952249603832947722755875621254649343308896815744317474423022888479496934494179003874644952123934194208839303117966514410977578548708062423 : Int) * 1099511627776 < ((1595785443393 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 48117581320963239863744824111483842185132953631603743682588895214897110771090769735580922717661808077162137145387504426517919409559913023995955515673380871098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G015082P06AtanPositive.lo) = N3.frac (1595785443393) 1099511627776 := root129_rdn_cert (1595785443393 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1595785443396 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11243781617548042954890644924043692535824411475046335246561711860444324172628456307879228445679626303537321328977031258611382656857143578310979362092015807319828135344603135 rfl
  have hInt17 : (475561383765062815046544226575376807921256297203647884690818247561993476613385024656801286686428664334018464149092599620861270216338767853007516208242831936844942145223576361 : Int) * 1099511627776 ≤ (1595785443396 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 316422618232855758233429643728398982601061457333864450180715754085978668847479466635936107796143379827266435752191731849411264723385984266327206249604521792680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G015082P06AtanPositive.hi) = N3.frac (1595785443396) 1099511627776 := root129_rup_cert (1595785443396 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082P06AtanValue.lo = N3.frac (1595785443393) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082P06AtanValue.hi = N3.frac (398946360849) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595785443393 : Int) * 1099511627776 = (1595785443393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082P06AtanPositive.lo) = q11EdgeS002G015082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595785443396 : Int) * 274877906944 = (398946360849 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082P06AtanPositive.hi) = q11EdgeS002G015082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082P06 : EV := ⟨⟨((-746391752983 : Rat) / 1099511627776), ((-186597938245 : Rat) / 274877906944)⟩, ⟨((744148715303 : Rat) / 2199023255552), ((744148715305 : Rat) / 2199023255552)⟩, ⟨((1595785443393 : Rat) / 1099511627776), ((398946360849 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G015082P06AtU_exact : edge q11EdgeS002G015082P06U q11EdgeS002G015082Y = q11EdgeS002G015082P06 := by
  refine q11Edge082_exact q11EdgeS002G015082P06U q11EdgeS002G015082Y q11EdgeS002G015082P06LogArgument q11EdgeS002G015082P06AtanArgument q11EdgeS002G015082P06LogValue q11EdgeS002G015082P06AtanValue q11EdgeS002G015082P06
    q11EdgeS002G015082P06LogArgument_exact q11EdgeS002G015082P06AtanArgument_exact q11EdgeS002G015082P06LogValue_exact q11EdgeS002G015082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082P06U = N3.frac (7001033986403228746929) (5026922286208286605000) := rfl
  have hBridge5 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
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
  have hInt17 : 0 < (5026922286208286605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5026922286208286604999 rfl
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (7001033986403228746929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7001033986403228746929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082P06LogValue.lo = N3.frac (744148715303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082P06LogValue.hi = N3.frac (744148715305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (744148715303 : Int) * (2199023255552 : Int) = (744148715303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) = N3.frac (744148715303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (744148715305 : Int) * (2199023255552 : Int) = (744148715305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) = N3.frac (744148715305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082P06AtanValue.lo = N3.frac (1595785443393) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082P06AtanValue.hi = N3.frac (398946360849) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((744148715303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454874540249 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1454874540249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7001033986403228746929 : Int) * (-1454874540249 : Int) * (11054319011224649120086973480960000 : Int) = (-10185626102236021140317509245645321 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10185626102236021140317509245645321) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1595785443393 : Int) * (8636186727519257125067948032 : Int) = (2094937052825926110970078125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.lo) = N3.frac (2094937052825926110970078125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10185626102236021140317509245645321 : Int) * 8636186727519257125067948032 + (2094937052825926110970078125 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (-7504106674618835718275809245645321 : Int) * 11054319011224649120086973480960000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.lo)) = N3.frac (-7504106674618835718275809245645321) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((744148715305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454874540247 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1454874540247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7001033986403228746929 : Int) * (-1454874540247 : Int) * (11054319011224649120086973480960000 : Int) = (-10185626102222019072344702788151463 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10185626102222019072344702788151463) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (398946360849 : Int) * (2159046681879814281266987008 : Int) = (523734263207466123006328125 : Int) * 1005384457241657321 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.hi) = N3.frac (523734263207466123006328125) (2159046681879814281266987008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2159046681879814281266987008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10185626102222019072344702788151463 : Int) * 2159046681879814281266987008 + (523734263207466123006328125 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (-7504106674599792522552302788151463 : Int) * 11054319011224649120086973480960000 * 2159046681879814281266987008 := rfl
  have hBridge77 : ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.hi)) = N3.frac (-7504106674599792522552302788151463) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-746391752983 : Int) * 11054319011224649120086973480960000 ≤ (-7504106674618835718275809245645321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6366665409439438073610441435643904 rfl
  have hInt80 : (-7504106674618835718275809245645321 : Int) * 1099511627776 < ((-746391752983 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4687653601785211046476532045316095 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.lo))) = N3.frac (-746391752983) 1099511627776 := root129_rdn_cert (-746391752983 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-746391752980 : Int)-1) * 11054319011224649120086973480960000 < (-7504106674599792522552302788151463 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5196242514999686938955657575923711 rfl
  have hInt84 : (-7504106674599792522552302788151463 : Int) * 1099511627776 ≤ (-746391752980 : Int) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5858076496224962181131315905036288 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.hi))) = N3.frac (-746391752980) 1099511627776 := root129_rup_cert (-746391752980 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082P06.g.lo = N3.frac (-746391752983) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-746391752983 : Int) * 1099511627776 = (-746391752983 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.lo))) = q11EdgeS002G015082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082P06.g.hi = N3.frac (-186597938245) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-746391752980 : Int) * 274877906944 = (-186597938245 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082P06AtanValue.hi))) = q11EdgeS002G015082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082P06.l.lo = N3.frac (744148715303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744148715303 : Int) * 2199023255552 = (744148715303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.lo) = q11EdgeS002G015082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082P06.l.hi = N3.frac (744148715305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (744148715305 : Int) * 2199023255552 = (744148715305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082P06LogValue.hi) = q11EdgeS002G015082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082P06.a.lo = N3.frac (1595785443393) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1595785443393 : Int) * 1099511627776 = (1595785443393 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082P06AtanValue.lo = q11EdgeS002G015082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082P06.a.hi = N3.frac (398946360849) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (398946360849 : Int) * 274877906944 = (398946360849 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G015082P06AtanValue.hi = q11EdgeS002G015082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082P06_exact : edge (q11EdgeS002G015082X - pinnedEdge 6) q11EdgeS002G015082Y = q11EdgeS002G015082P06 := by
  rw [q11EdgeS002G015082P06U_exact]
  exact q11EdgeS002G015082P06AtU_exact

end Li2Lean.P0.Q11Data
end
