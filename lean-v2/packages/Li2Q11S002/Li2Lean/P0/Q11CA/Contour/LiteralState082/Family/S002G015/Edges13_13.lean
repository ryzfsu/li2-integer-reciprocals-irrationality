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
def q11EdgeS002G015082F04U : Rat := ((34649106560548805074429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082F04LogArgument : Rat := ((1201266501249790623535821991318199020229676041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082F04AtanArgument : Rat := ((34649106560548805074429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082F04U_exact : q11EdgeS002G015082X + frequencyEdge 4 = q11EdgeS002G015082F04U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 2 + (9 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (34649106560548805074429 : Int) * 5026922286208286605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G015082X + frequencyEdge 4) = N3.frac (34649106560548805074429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082F04U = N3.frac (34649106560548805074429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34649106560548805074429 : Int) * 5026922286208286605000 = (34649106560548805074429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X + frequencyEdge 4) = q11EdgeS002G015082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082F04LogArgument_exact : q11EdgeS002G015082F04U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082F04LogArgument := by
  have hBridge1 : q11EdgeS002G015082F04U = N3.frac (34649106560548805074429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34649106560548805074429 : Int) * (34649106560548805074429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (1200560585444266244609419491318199020229676041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082F04U * q11EdgeS002G015082F04U) = N3.frac (1200560585444266244609419491318199020229676041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04U ^ 2) = (q11EdgeS002G015082F04U * q11EdgeS002G015082F04U) := pow_two q11EdgeS002G015082F04U
  have hBridge8 : (q11EdgeS002G015082F04U ^ 2) = N3.frac (1200560585444266244609419491318199020229676041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1200560585444266244609419491318199020229676041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082F04U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082F04LogArgument = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 = (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082F04U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082F04AtanArgument_exact : q11EdgeS002G015082F04U / q11EdgeS002G015082Y = q11EdgeS002G015082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G015082F04U = N3.frac (34649106560548805074429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34649106560548805074429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (34649106560548805074429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082F04U / q11EdgeS002G015082Y) = N3.frac (34649106560548805074429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082F04AtanArgument = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34649106560548805074429 : Int) * 840187958450000000000 = (34649106560548805074429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082F04U / q11EdgeS002G015082Y) = q11EdgeS002G015082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082F04LogK : Int := 6
def q11EdgeS002G015082F04LogDown : Rat := ((408342779629 : Rat) / 549755813888)
def q11EdgeS002G015082F04LogUp : Rat := ((816685559259 : Rat) / 1099511627776)
def q11EdgeS002G015082F04LogY : Rat := ((-141413034259 : Rat) / 958098593517)
theorem q11EdgeS002G015082F04LogK_exact : logRed q11EdgeS002G015082F04LogArgument = q11EdgeS002G015082F04LogK := by
  have hBridge1 : q11EdgeS002G015082F04LogArgument = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8234731573604761975213169078323023382298439 : Int) * 1201266501249790623535821991318199020229676041 + (391457367253734116414668865462828657146275478 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082F04LogArgument.num = (1201266501249790623535821991318199020229676041 : Int) ∧ q11EdgeS002G015082F04LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-8234731573604761975213169078323023382298439) (391457367253734116414668865462828657146275478) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1201266501249790623535821991318199020229676041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1201266501249790623535821991318199020229676041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1201266501249790623535821991318199020229676041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (808638325490481502372574123834317632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1201266501249790623535821991318199020229676041 : Int) * 1 * (808638325490481502372574123834317632800000000 : Int) = (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082F04LogArgument / pow2z (5 : Int)) = N3.frac (1201266501249790623535821991318199020229676041) (808638325490481502372574123834317632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (808638325490481502372574123834317632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 808638325490481502372574123834317632799999999 rfl
  have hInt41 : (4 : Int) * 808638325490481502372574123834317632800000000 < (1201266501249790623535821991318199020229676041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369246201787445861117169478617326529489028122 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G015082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G015082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1201266501249790623535821991318199020229676041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G015082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G015082F04LogDown_exact : rdn (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK) = q11EdgeS002G015082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogArgument = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1617276650980963004745148247668635265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1201266501249790623535821991318199020229676041 : Int) * 1 * (1617276650980963004745148247668635265600000000 : Int) = (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK) = N3.frac (1201266501249790623535821991318199020229676041) (1617276650980963004745148247668635265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1617276650980963004745148247668635265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (816685559258 : Int) * 1617276650980963004745148247668635265600000000 ≤ (1201266501249790623535821991318199020229676041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 644581021354149911072658153302088296257314816 rfl
  have hInt18 : (1201266501249790623535821991318199020229676041 : Int) * 1099511627776 < ((816685559258 : Int)+1) * 1617276650980963004745148247668635265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 972695629626813093672490094366546969342685183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK)) = N3.frac (816685559258) 1099511627776 := root129_rdn_cert (816685559258 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F04LogDown = N3.frac (408342779629) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816685559258 : Int) * 549755813888 = (408342779629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK)) = q11EdgeS002G015082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F04LogUp_exact : rup (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK) = q11EdgeS002G015082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G015082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogArgument = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1617276650980963004745148247668635265600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1201266501249790623535821991318199020229676041 : Int) * 1 * (1617276650980963004745148247668635265600000000 : Int) = (1201266501249790623535821991318199020229676041 : Int) * 25269947671577546949142941369822426025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK) = N3.frac (1201266501249790623535821991318199020229676041) (1617276650980963004745148247668635265600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1617276650980963004745148247668635265600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((816685559259 : Int)-1) * 1617276650980963004745148247668635265600000000 < (1201266501249790623535821991318199020229676041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 644581021354149911072658153302088296257314815 rfl
  have hInt18 : (1201266501249790623535821991318199020229676041 : Int) * 1099511627776 ≤ (816685559259 : Int) * 1617276650980963004745148247668635265600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 972695629626813093672490094366546969342685184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK)) = N3.frac (816685559259) 1099511627776 := root129_rup_cert (816685559259 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F04LogUp = N3.frac (816685559259) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (816685559259 : Int) * 1099511627776 = (816685559259 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082F04LogArgument / pow2z q11EdgeS002G015082F04LogK)) = q11EdgeS002G015082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F04LogY_exact : logCoordinate q11EdgeS002G015082F04LogDown = q11EdgeS002G015082F04LogY := by
  have hBridge1 : q11EdgeS002G015082F04LogDown = N3.frac (408342779629) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((408342779629 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-141413034259 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082F04LogDown - (1 : Rat)) = N3.frac (-141413034259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((408342779629 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (958098593517 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082F04LogDown + (1 : Rat)) = N3.frac (958098593517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-141413034259 : Int) * 549755813888 * (958098593517 : Int) = (-141413034259 : Int) * 549755813888 * (958098593517 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082F04LogDown - (1 : Rat)) / (q11EdgeS002G015082F04LogDown + (1 : Rat))) = N3.frac (-141413034259) (958098593517) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082F04LogDown = ((q11EdgeS002G015082F04LogDown - (1 : Rat)) / (q11EdgeS002G015082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082F04LogDown = N3.frac (-141413034259) (958098593517) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt23 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-141413034259 : Int) * 958098593517 = (-141413034259 : Int) * 958098593517 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082F04LogDown = q11EdgeS002G015082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082F04LogH0 : Rat := ((4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156 : Rat) / 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855)
def q11EdgeS002G015082F04LogH1 : Rat := ((1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621 : Rat) / 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695)
def q11EdgeS002G015082F04LogH2 : Rat := ((960355535505454857089601407797372677458262441341152118140070248489698976 : Rat) / 4726954215330159120140394859191025280995024928470273493630894440184061255)
def q11EdgeS002G015082F04LogH3 : Rat := ((1047651765840085340250644006345629347273840519215 : Rat) / 7209232406205199555410327975439132278649868945013)
def q11EdgeS002G015082F04LogH4 : Rat := ((126882233089096586516468 : Rat) / 1121942451543532170969131)
def q11EdgeS002G015082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F04LogP1 : Rat := ((19997646258337107679081 : Rat) / 917952914899253594429289)
def q11EdgeS002G015082F04LogP2 : Rat := ((399905855873584122798348090645091378485004561 : Rat) / 842637553972036311671337036090288188413621045521)
def q11EdgeS002G015082F04LogP3 : Rat := ((7997175842397478189251043018843818834846827731080825563520409288441 : Rat) / 773501598872207856022973704231258682344640442840590208048691817484664569)
def q11EdgeS002G015082F04LogP4 : Rat := ((159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721 : Rat) / 710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441)
def q11EdgeS002G015082F04LogP5 : Rat := ((3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401 : Rat) / 651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449)
def q11EdgeS002G015082F04LogP6 : Rat := ((63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481 : Rat) / 598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761)
theorem q11EdgeS002G015082F04LogH6_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 6 0 = q11EdgeS002G015082F04LogH6 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082F04LogH5_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 5 1 = q11EdgeS002G015082F04LogH5 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 917952914899253594429289 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH6)) = q11EdgeS002G015082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 5 0 q11EdgeS002G015082F04LogH6 q11EdgeS002G015082F04LogH5 q11EdgeS002G015082F04LogH6_exact hBridge32
theorem q11EdgeS002G015082F04LogH4_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 4 2 = q11EdgeS002G015082F04LogH4 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH4 = N3.frac (126882233089096586516468) (1121942451543532170969131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10097482063891789538722179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (1 : Int) * (10097482063891789538722179 : Int) = (19997646258337107679081 : Int) * 917952914899253594429289 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH5) = N3.frac (19997646258337107679081) (10097482063891789538722179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10097482063891789538722179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1121942451543532170969131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10097482063891789538722179 + (19997646258337107679081 : Int) * 9) * (1121942451543532170969131 : Int) = (126882233089096586516468 : Int) * 9 * 10097482063891789538722179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH5)) = N3.frac (126882233089096586516468) (1121942451543532170969131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1121942451543532170969131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1121942451543532170969131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (126882233089096586516468 : Int) * 1121942451543532170969131 = (126882233089096586516468 : Int) * 1121942451543532170969131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH5)) = q11EdgeS002G015082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 4 1 q11EdgeS002G015082F04LogH5 q11EdgeS002G015082F04LogH4 q11EdgeS002G015082F04LogH5_exact hBridge32
theorem q11EdgeS002G015082F04LogH3_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 3 3 = q11EdgeS002G015082F04LogH3 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH3 = N3.frac (1047651765840085340250644006345629347273840519215) (7209232406205199555410327975439132278649868945013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH4 = N3.frac (126882233089096586516468) (1121942451543532170969131) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1121942451543532170969131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029890343743599936487189710777018896949981277859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (126882233089096586516468 : Int) * (1029890343743599936487189710777018896949981277859 : Int) = (2537346013783629109064899366944350046265605908 : Int) * 917952914899253594429289 * 1121942451543532170969131 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH4) = N3.frac (2537346013783629109064899366944350046265605908) (1029890343743599936487189710777018896949981277859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029890343743599936487189710777018896949981277859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7209232406205199555410327975439132278649868945013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1029890343743599936487189710777018896949981277859 + (2537346013783629109064899366944350046265605908 : Int) * 7) * (7209232406205199555410327975439132278649868945013 : Int) = (1047651765840085340250644006345629347273840519215 : Int) * 7 * 1029890343743599936487189710777018896949981277859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH4)) = N3.frac (1047651765840085340250644006345629347273840519215) (7209232406205199555410327975439132278649868945013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7209232406205199555410327975439132278649868945013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7209232406205199555410327975439132278649868945013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1047651765840085340250644006345629347273840519215 : Int) * 7209232406205199555410327975439132278649868945013 = (1047651765840085340250644006345629347273840519215 : Int) * 7209232406205199555410327975439132278649868945013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH4)) = q11EdgeS002G015082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 3 2 q11EdgeS002G015082F04LogH4 q11EdgeS002G015082F04LogH3 q11EdgeS002G015082F04LogH4_exact hBridge32
theorem q11EdgeS002G015082F04LogH2_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 2 4 = q11EdgeS002G015082F04LogH2 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH2 = N3.frac (960355535505454857089601407797372677458262441341152118140070248489698976) (4726954215330159120140394859191025280995024928470273493630894440184061255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH3 = N3.frac (1047651765840085340250644006345629347273840519215) (7209232406205199555410327975439132278649868945013) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7209232406205199555410327975439132278649868945013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (945390843066031824028078971838205056199004985694054698726178888036812251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (1047651765840085340250644006345629347273840519215 : Int) * (945390843066031824028078971838205056199004985694054698726178888036812251 : Int) = (2992938487884606612304487191833524251851491129419483882778272090577345 : Int) * 917952914899253594429289 * 7209232406205199555410327975439132278649868945013 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH3) = N3.frac (2992938487884606612304487191833524251851491129419483882778272090577345) (945390843066031824028078971838205056199004985694054698726178888036812251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (945390843066031824028078971838205056199004985694054698726178888036812251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4726954215330159120140394859191025280995024928470273493630894440184061255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 945390843066031824028078971838205056199004985694054698726178888036812251 + (2992938487884606612304487191833524251851491129419483882778272090577345 : Int) * 5) * (4726954215330159120140394859191025280995024928470273493630894440184061255 : Int) = (960355535505454857089601407797372677458262441341152118140070248489698976 : Int) * 5 * 945390843066031824028078971838205056199004985694054698726178888036812251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH3)) = N3.frac (960355535505454857089601407797372677458262441341152118140070248489698976) (4726954215330159120140394859191025280995024928470273493630894440184061255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4726954215330159120140394859191025280995024928470273493630894440184061255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4726954215330159120140394859191025280995024928470273493630894440184061255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (960355535505454857089601407797372677458262441341152118140070248489698976 : Int) * 4726954215330159120140394859191025280995024928470273493630894440184061255 = (960355535505454857089601407797372677458262441341152118140070248489698976 : Int) * 4726954215330159120140394859191025280995024928470273493630894440184061255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH3)) = q11EdgeS002G015082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 2 3 q11EdgeS002G015082F04LogH3 q11EdgeS002G015082F04LogH2 q11EdgeS002G015082F04LogH3_exact hBridge32
theorem q11EdgeS002G015082F04LogH1_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 1 5 = q11EdgeS002G015082F04LogH1 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH1 = N3.frac (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621) (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH2 = N3.frac (960355535505454857089601407797372677458262441341152118140070248489698976) (4726954215330159120140394859191025280995024928470273493630894440184061255) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4726954215330159120140394859191025280995024928470273493630894440184061255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (960355535505454857089601407797372677458262441341152118140070248489698976 : Int) * (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) = (19204850281273988687132627140439355814646625380895392814580058420047925078887493175335702321056 : Int) * 917952914899253594429289 * 4726954215330159120140394859191025280995024928470273493630894440184061255 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH2) = N3.frac (19204850281273988687132627140439355814646625380895392814580058420047925078887493175335702321056) (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 + (19204850281273988687132627140439355814646625380895392814580058420047925078887493175335702321056 : Int) * 3) * (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) = (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621 : Int) * 3 * 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH2)) = N3.frac (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621) (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621 : Int) * 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 = (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621 : Int) * 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH2)) = q11EdgeS002G015082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 1 4 q11EdgeS002G015082F04LogH2 q11EdgeS002G015082F04LogH1 q11EdgeS002G015082F04LogH2_exact hBridge32
theorem q11EdgeS002G015082F04LogH0_exact : hsum (q11EdgeS002G015082F04LogY ^ 2) 0 6 = q11EdgeS002G015082F04LogH0 := by
  have hBridge1 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt2 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge6 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge8 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F04LogH0 = N3.frac (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156) (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F04LogH1 = N3.frac (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621) (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695) := rfl
  have hInt19 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19997646258337107679081 : Int) * (1465578650467151857105424788349778649004531737973835803066246594960698224398619232644361016353621 : Int) * (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) = (29308123415813187104531694429220581704528969063320719474333714166895692677129512246895593779982855527905461460880302301 : Int) * 917952914899253594429289 * 4339121400557633605254876483628017879569655337778821230754999609621950897959195218407075942097695 := rfl
  have hBridge23 : ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH1) = N3.frac (29308123415813187104531694429220581704528969063320719474333714166895692677129512246895593779982855527905461460880302301) (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 + (29308123415813187104531694429220581704528969063320719474333714166895692677129512246895593779982855527905461460880302301 : Int) * 1) * (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) = (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156 : Int) * 1 * 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH1)) = N3.frac (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156) (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156 : Int) * 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 = (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156 : Int) * 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F04LogY ^ 2) * q11EdgeS002G015082F04LogH1)) = q11EdgeS002G015082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 0 5 q11EdgeS002G015082F04LogH1 q11EdgeS002G015082F04LogH0 q11EdgeS002G015082F04LogH1_exact hBridge32
theorem q11EdgeS002G015082F04LogP0_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F04LogP0 := by
  have hBridge1 : q11EdgeS002G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082F04LogP1_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F04LogP1 := by
  have hBridge1 : q11EdgeS002G015082F04LogP1 = N3.frac (19997646258337107679081) (917952914899253594429289) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19997646258337107679081 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 1 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP0 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19997646258337107679081 : Int) * 917952914899253594429289 = (19997646258337107679081 : Int) * 917952914899253594429289 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP0 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 0 q11EdgeS002G015082F04LogP0 q11EdgeS002G015082F04LogP1 q11EdgeS002G015082F04LogP0_exact hBridge19
theorem q11EdgeS002G015082F04LogP2_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F04LogP2 := by
  have hBridge1 : q11EdgeS002G015082F04LogP2 = N3.frac (399905855873584122798348090645091378485004561) (842637553972036311671337036090288188413621045521) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP1 = N3.frac (19997646258337107679081) (917952914899253594429289) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842637553972036311671337036090288188413621045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19997646258337107679081 : Int) * (19997646258337107679081 : Int) * (842637553972036311671337036090288188413621045521 : Int) = (399905855873584122798348090645091378485004561 : Int) * 917952914899253594429289 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP1 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (399905855873584122798348090645091378485004561) (842637553972036311671337036090288188413621045521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842637553972036311671337036090288188413621045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842637553972036311671337036090288188413621045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (399905855873584122798348090645091378485004561 : Int) * 842637553972036311671337036090288188413621045521 = (399905855873584122798348090645091378485004561 : Int) * 842637553972036311671337036090288188413621045521 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP1 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 1 q11EdgeS002G015082F04LogP1 q11EdgeS002G015082F04LogP2 q11EdgeS002G015082F04LogP1_exact hBridge19
theorem q11EdgeS002G015082F04LogP3_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F04LogP3 := by
  have hBridge1 : q11EdgeS002G015082F04LogP3 = N3.frac (7997175842397478189251043018843818834846827731080825563520409288441) (773501598872207856022973704231258682344640442840590208048691817484664569) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP2 = N3.frac (399905855873584122798348090645091378485004561) (842637553972036311671337036090288188413621045521) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (842637553972036311671337036090288188413621045521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (773501598872207856022973704231258682344640442840590208048691817484664569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (399905855873584122798348090645091378485004561 : Int) * (19997646258337107679081 : Int) * (773501598872207856022973704231258682344640442840590208048691817484664569 : Int) = (7997175842397478189251043018843818834846827731080825563520409288441 : Int) * 842637553972036311671337036090288188413621045521 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP2 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (7997175842397478189251043018843818834846827731080825563520409288441) (773501598872207856022973704231258682344640442840590208048691817484664569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (773501598872207856022973704231258682344640442840590208048691817484664569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (773501598872207856022973704231258682344640442840590208048691817484664569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7997175842397478189251043018843818834846827731080825563520409288441 : Int) * 773501598872207856022973704231258682344640442840590208048691817484664569 = (7997175842397478189251043018843818834846827731080825563520409288441 : Int) * 773501598872207856022973704231258682344640442840590208048691817484664569 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP2 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 2 q11EdgeS002G015082F04LogP2 q11EdgeS002G015082F04LogP3 q11EdgeS002G015082F04LogP2_exact hBridge19
theorem q11EdgeS002G015082F04LogP4_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F04LogP4 := by
  have hBridge1 : q11EdgeS002G015082F04LogP4 = N3.frac (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721) (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP3 = N3.frac (7997175842397478189251043018843818834846827731080825563520409288441) (773501598872207856022973704231258682344640442840590208048691817484664569) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (773501598872207856022973704231258682344640442840590208048691817484664569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7997175842397478189251043018843818834846827731080825563520409288441 : Int) * (19997646258337107679081 : Int) * (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 : Int) = (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721 : Int) * 773501598872207856022973704231258682344640442840590208048691817484664569 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP3 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721) (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721 : Int) * 710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 = (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721 : Int) * 710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP3 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 3 q11EdgeS002G015082F04LogP3 q11EdgeS002G015082F04LogP4 q11EdgeS002G015082F04LogP3_exact hBridge19
theorem q11EdgeS002G015082F04LogP5_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F04LogP5 := by
  have hBridge1 : q11EdgeS002G015082F04LogP5 = N3.frac (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401) (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP4 = N3.frac (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721) (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (159924693561983836847345991159444854802845512095057149368444740426960385418779540190802721 : Int) * (19997646258337107679081 : Int) * (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 : Int) = (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401 : Int) * 710038047363976408132616151866402925747761782545625292305363572483591965120595581193885154161441 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP4 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401) (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401 : Int) * 651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 = (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401 : Int) * 651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP4 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 4 q11EdgeS002G015082F04LogP4 q11EdgeS002G015082F04LogP5 q11EdgeS002G015082F04LogP4_exact hBridge19
theorem q11EdgeS002G015082F04LogP6_exact : (q11EdgeS002G015082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F04LogP6 := by
  have hBridge1 : q11EdgeS002G015082F04LogP6 = N3.frac (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481) (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761) := rfl
  have hBridge2 : q11EdgeS002G015082F04LogP5 = N3.frac (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401) (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449) := rfl
  have hBridge3 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hInt4 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge8 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge10 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge9.trans hBridge8
  have hInt11 : (651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3198117449825514608261231591394617657179826881914807629780987656154638025168028543351620644647197883178649579401 : Int) * (19997646258337107679081 : Int) * (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 : Int) = (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481 : Int) * 651781495267136428746197829508531075847438851314957241025141190140891135710463878504577407167609384547135639413764845449 * 917952914899253594429289 := rfl
  have hBridge15 : (q11EdgeS002G015082F04LogP5 * (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481) (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481 : Int) * 598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 = (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481 : Int) * 598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 := rfl
  have hBridge19 : (q11EdgeS002G015082F04LogP5 * (q11EdgeS002G015082F04LogY ^ 2)) = q11EdgeS002G015082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04LogY ^ 2) 5 q11EdgeS002G015082F04LogP5 q11EdgeS002G015082F04LogP6 q11EdgeS002G015082F04LogP5_exact hBridge19
def q11EdgeS002G015082F04LogPositive : QI := ⟨((4245781573811 : Rat) / 1099511627776), ((1061445393471 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082F04LogPositive_exact : logPos q11EdgeS002G015082F04LogArgument q11EdgeS002G015082F04LogK = q11EdgeS002G015082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082F04LogArgument q11EdgeS002G015082F04LogK q11EdgeS002G015082F04LogDown q11EdgeS002G015082F04LogUp q11EdgeS002G015082F04LogY q11EdgeS002G015082F04LogH0 q11EdgeS002G015082F04LogP6 q11EdgeS002G015082F04LogPositive
    q11EdgeS002G015082F04LogDown_exact q11EdgeS002G015082F04LogUp_exact q11EdgeS002G015082F04LogY_exact q11EdgeS002G015082F04LogH0_exact q11EdgeS002G015082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04LogDown = N3.frac (408342779629) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G015082F04LogUp = N3.frac (816685559259) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G015082F04LogY = N3.frac (-141413034259) (958098593517) := rfl
  have hBridge7 : q11EdgeS002G015082F04LogH0 = N3.frac (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156) (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855) := rfl
  have hBridge8 : q11EdgeS002G015082F04LogP6 = N3.frac (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481) (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (408342779629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408342779628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (958098593517 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 958098593516 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-141413034259 : Int) * 1 < (0 : Int) * 958098593517 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141413034258 rfl
  have hBridge16 : q11EdgeS002G015082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G015082F04LogY) = N3.frac (141413034259) (958098593517) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-141413034259) (958098593517))
  have hInt18 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-141413034259 : Int) * (4012417261159424696109073985870243822994433060432503859072418765027897077574408769774868637582040205538178813433887691156 : Int) * (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) = (-567408099613740674611603143564634471669794894341223885580157662780884480521755847981843542363613706508885882076594329501001839313404 : Int) * 958098593517 * 3983109137743611509004542291441023241289904091369183139598085050861001384897279257527973043802057350010273351973007388855 := rfl
  have hBridge22 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0) = N3.frac (-567408099613740674611603143564634471669794894341223885580157662780884480521755847981843542363613706508885882076594329501001839313404) (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-567408099613740674611603143564634471669794894341223885580157662780884480521755847981843542363613706508885882076594329501001839313404 : Int) * (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) = (-1134816199227481349223206287129268943339589788682447771160315325561768961043511695963687084727227413017771764153188659002003678626808 : Int) * 1 * 3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) = N3.frac (-1134816199227481349223206287129268943339589788682447771160315325561768961043511695963687084727227413017771764153188659002003678626808) (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (573234914039555166899719355675046872441771811148234951309029532422744627132669236776910182215691533290743998123030644303296474413491264470902484527869401437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141413034259 : Int) * (63954821454225814909758679518131365484168567568618733828495291014887047218452135911090790729958210507150024831470172262061667936210481 : Int) * (573234914039555166899719355675046872441771811148234951309029532422744627132669236776910182215691533290743998123030644303296474413491264470902484527869401437 : Int) = (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 958098593517 * 598304723457861945604594713977908331314283856649761510944106804741588227216265334089788194158501427744815360540834342821840590235163490443955761 := rfl
  have hBridge32 : ((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) = N3.frac (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579) (573234914039555166899719355675046872441771811148234951309029532422744627132669236776910182215691533290743998123030644303296474413491264470902484527869401437) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (958098593517 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-141413034259 : Int) * (-141413034259 : Int) * (917952914899253594429289 : Int) = (19997646258337107679081 : Int) * 958098593517 * 958098593517 := rfl
  have hBridge37 : (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) = N3.frac (19997646258337107679081) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G015082F04LogY ^ 2) = (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogY) := pow_two q11EdgeS002G015082F04LogY
  have hBridge39 : (q11EdgeS002G015082F04LogY ^ 2) = N3.frac (19997646258337107679081) (917952914899253594429289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 917952914899253594429289 - (19997646258337107679081 : Int) * 1) * (917952914899253594429289 : Int) = (897955268640916486750208 : Int) * 1 * 917952914899253594429289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2)) = N3.frac (897955268640916486750208) (917952914899253594429289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (573234914039555166899719355675046872441771811148234951309029532422744627132669236776910182215691533290743998123030644303296474413491264470902484527869401437 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (917952914899253594429289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (560746965204892530748256163288680739487872821592582336003549934260651785143465711707322465223629141838794381794646719167652966335511023232796688584135409664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (897955268640916486750208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 917952914899253594429289 * (560746965204892530748256163288680739487872821592582336003549934260651785143465711707322465223629141838794381794646719167652966335511023232796688584135409664 : Int) = (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 573234914039555166899719355675046872441771811148234951309029532422744627132669236776910182215691533290743998123030644303296474413491264470902484527869401437 * (897955268640916486750208 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))) = N3.frac (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579) (560746965204892530748256163288680739487872821592582336003549934260651785143465711707322465223629141838794381794646719167652966335511023232796688584135409664) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (560746965204892530748256163288680739487872821592582336003549934260651785143465711707322465223629141838794381794646719167652966335511023232796688584135409664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * (280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 : Int) = (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 1 * 560746965204892530748256163288680739487872821592582336003549934260651785143465711707322465223629141838794381794646719167652966335511023232796688584135409664 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2)))) = N3.frac (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579) (280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G015082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G015082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G015082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G015082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((816685559259 : Int) * 549755813888 - (408342779629 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (816685559258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (408342779629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (816685559258 : Int) = (1 : Int) * 1099511627776 * (408342779629 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) / q11EdgeS002G015082F04LogDown) = N3.frac (1) (816685559258) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1134816199227481349223206287129268943339589788682447771160315325561768961043511695963687084727227413017771764153188659002003678626808 : Int) * 280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 - (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035) * (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) = (-4585563833156618182056129089972858134250393413876662429540696211806040599663895801515588836360416128291644403197960041129603608421214522578458991909600464133 : Int) * 3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 * 280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) = N3.frac (-4585563833156618182056129089972858134250393413876662429540696211806040599663895801515588836360416128291644403197960041129603608421214522578458991909600464133) (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G015082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4585563833156618182056129089972858134250393413876662429540696211806040599663895801515588836360416128291644403197960041129603608421214522578458991909600464133 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) * (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Int) = (5678812554057186978767751258040485142594449201171061659240524290068963804504473263155819291145801152137351195423174008678152008129376728760734044161372564313612154492015627 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogK : Rat) * L2.lo)) = N3.frac (5678812554057186978767751258040485142594449201171061659240524290068963804504473263155819291145801152137351195423174008678152008129376728760734044161372564313612154492015627) (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1134816199227481349223206287129268943339589788682447771160315325561768961043511695963687084727227413017771764153188659002003678626808 : Int) * 280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 + (9044045357334663364155897140120112398875179767712037340198206818708396887318322552546806167554980040085940225945392171431558173834014576287868579 : Int) * 3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035) * (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) = (-4585563832161773192749316119915709448837181050000392655092372104384237849605972143910573355580267449860596598788506616275610469563743123456717388517934920443 : Int) * 3816211262696864805729305950193988674635165630792638224846115555896468836736272422157529007550640581195815084026043476210624201053035 * 280373482602446265374128081644340369743936410796291168001774967130325892571732855853661232611814570919397190897323359583826483167755511616398344292067704832 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) = N3.frac (-4585563832161773192749316119915709448837181050000392655092372104384237849605972143910573355580267449860596598788506616275610469563743123456717388517934920443) (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816685559258 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4585563832161773192749316119915709448837181050000392655092372104384237849605972143910573355580267449860596598788506616275610469563743123456717388517934920443 : Int) * 816685559258 + (1 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) * (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) = (-4585563832142891333791083916149812890454620733082610665966973278707506707397087696865326753228776936500159856997687016247245907812269323192855599490236969723 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 * 816685559258 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) / q11EdgeS002G015082F04LogDown)) = N3.frac (-4585563832142891333791083916149812890454620733082610665966973278707506707397087696865326753228776936500159856997687016247245907812269323192855599490236969723) (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G015082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4585563832142891333791083916149812890454620733082610665966973278707506707397087696865326753228776936500159856997687016247245907812269323192855599490236969723 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760) * (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Int) = (5678812554153863504680757890185589790361443195668044623335565750932202137034246388213351566124468509984869425190226833965566441952491305867998194005038909265567134733446133 : Int) * 15420541543134544595577044490438720335916502593796014240097623192167924091445307071951367793649801400566845499352784777110456574226553138901908936063723765760 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) / q11EdgeS002G015082F04LogDown)) + ((q11EdgeS002G015082F04LogK : Rat) * L2.hi)) = N3.frac (5678812554153863504680757890185589790361443195668044623335565750932202137034246388213351566124468509984869425190226833965566441952491305867998194005038909265567134733446133) (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4245781573811 : Int) * 1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 ≤ (5678812554057186978767751258040485142594449201171061659240524290068963804504473263155819291145801152137351195423174008678152008129376728760734044161372564313612154492015627 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1043519742570352189852355750718147511194956839113051378420249459088317245869717732750752461234500790001231045630012865864673129833539829703894839287012139854492437999255552 rfl
  have hInt115 : (5678812554057186978767751258040485142594449201171061659240524290068963804504473263155819291145801152137351195423174008678152008129376728760734044161372564313612154492015627 : Int) * 1099511627776 < ((4245781573811 : Int)+1) * 1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427097698905949441653328576449241436856162258958620511847849676517296852817006650789531485150863876037934975655309779047136464723893598002051981550363860145507562000744447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogK : Rat) * L2.lo))) = N3.frac (4245781573811) 1099511627776 := root129_rdn_cert (4245781573811 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4245781573884 : Int)-1) * 1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 < (5678812554153863504680757890185589790361443195668044623335565750932202137034246388213351566124468509984869425190226833965566441952491305867998194005038909265567134733446133 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1456028330615201401590742090816833707308506951033074683065288813934922856411287429301290623650101248187506739031561611384521851060203783494082600948280978579665564842590207 rfl
  have hInt119 : (5678812554153863504680757890185589790361443195668044623335565750932202137034246388213351566124468509984869425190226833965566441952491305867998194005038909265567134733446133 : Int) * 1099511627776 ≤ (4245781573884 : Int) * 1470617441476301631505684327167388948051119098071671890268099135605614098686724383540283946385364666039166021285322644911809594557433427705946820837376000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14589110861100229914942236350555240742612147038597207202810321670691242275436954238993322735263417851659282253761033527287743497229644211864219889095021420334435157409792 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) / q11EdgeS002G015082F04LogDown)) + ((q11EdgeS002G015082F04LogK : Rat) * L2.hi))) = N3.frac (4245781573884) 1099511627776 := root129_rup_cert (4245781573884 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G015082F04LogPositive.lo = N3.frac (4245781573811) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G015082F04LogPositive.hi = N3.frac (1061445393471) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4245781573811 : Int) * 1099511627776 = (4245781573811 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogK : Rat) * L2.lo))) = q11EdgeS002G015082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4245781573884 : Int) * 274877906944 = (1061445393471 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G015082F04LogY * q11EdgeS002G015082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G015082F04LogY) * q11EdgeS002G015082F04LogP6) / ((1 : Rat) - (q11EdgeS002G015082F04LogY ^ 2))))) + ((q11EdgeS002G015082F04LogUp - q11EdgeS002G015082F04LogDown) / q11EdgeS002G015082F04LogDown)) + ((q11EdgeS002G015082F04LogK : Rat) * L2.hi))) = q11EdgeS002G015082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G015082F04LogValue : QI := ⟨((4245781573811 : Rat) / 1099511627776), ((1061445393471 : Rat) / 274877906944)⟩
theorem q11EdgeS002G015082F04LogValue_exact : logI q11EdgeS002G015082F04LogArgument = q11EdgeS002G015082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082F04LogArgument q11EdgeS002G015082F04LogK q11EdgeS002G015082F04LogPositive q11EdgeS002G015082F04LogValue q11EdgeS002G015082F04LogK_exact q11EdgeS002G015082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04LogArgument = N3.frac (1201266501249790623535821991318199020229676041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (1201266501249790623535821991318199020229676041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1201266501249790623535821991318199020229676040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F04LogPositive.lo = N3.frac (4245781573811) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G015082F04LogPositive.hi = N3.frac (1061445393471) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G015082F04LogValue.lo = N3.frac (4245781573811) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G015082F04LogValue.hi = N3.frac (1061445393471) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4245781573811 : Int) * 1099511627776 = (4245781573811 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G015082F04LogPositive.lo = q11EdgeS002G015082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061445393471 : Int) * 274877906944 = (1061445393471 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G015082F04LogPositive.hi = q11EdgeS002G015082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082F04AtanMagnitude : Rat := ((34649106560548805074429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082F04AtanReduced : Rat := ((840187958450000000000 : Rat) / 34649106560548805074429)
def q11EdgeS002G015082F04AtanRatio : Rat := ((840187958450000000000 : Rat) / 34649106560548805074429)
def q11EdgeS002G015082F04AtanDown : Rat := ((26661479083 : Rat) / 1099511627776)
def q11EdgeS002G015082F04AtanUp : Rat := ((6665369771 : Rat) / 274877906944)
def q11EdgeS002G015082F04AtanIndex : Nat := 0
theorem q11EdgeS002G015082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082F04AtanArgument = q11EdgeS002G015082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082F04AtanArgument = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (34649106560548805074429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34649106560548805074429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082F04AtanMagnitude = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34649106560548805074429 : Int) * 840187958450000000000 = (34649106560548805074429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082F04AtanArgument = q11EdgeS002G015082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082F04AtanMagnitude = q11EdgeS002G015082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G015082F04AtanMagnitude = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (34649106560548805074429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33808918602098805074428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (34649106560548805074429 : Int) = (840187958450000000000 : Int) * 1 * (34649106560548805074429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082F04AtanMagnitude) = N3.frac (840187958450000000000) (34649106560548805074429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082F04AtanReduced = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hInt14 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 34649106560548805074429 = (840187958450000000000 : Int) * 34649106560548805074429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082F04AtanMagnitude) = q11EdgeS002G015082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082F04AtanIndex_exact : atIdx q11EdgeS002G015082F04AtanReduced = q11EdgeS002G015082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G015082F04AtanReduced = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34649106560548805074429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34649106560548805074428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 34649106560548805074429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27927602892948805074428 rfl
  have hBridge13 : q11EdgeS002G015082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082F04AtanIndex]
theorem q11EdgeS002G015082F04AtanRatio_exact : (q11EdgeS002G015082F04AtanReduced - (q11EdgeS002G015082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082F04AtanReduced * ((q11EdgeS002G015082F04AtanIndex : Rat) / 4)) = q11EdgeS002G015082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G015082F04AtanReduced = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 34649106560548805074429) * (34649106560548805074429 : Int) = (840187958450000000000 : Int) * 34649106560548805074429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082F04AtanReduced - ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (34649106560548805074429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34649106560548805074429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082F04AtanReduced * ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082F04AtanReduced * ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (34649106560548805074429 : Int) = (840187958450000000000 : Int) * 34649106560548805074429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F04AtanReduced - ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F04AtanReduced * ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (34649106560548805074429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082F04AtanRatio = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hInt35 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34649106560548805074429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 34649106560548805074429 = (840187958450000000000 : Int) * 34649106560548805074429 := rfl
  have hBridge38 : ((q11EdgeS002G015082F04AtanReduced - ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F04AtanReduced * ((q11EdgeS002G015082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082F04AtanDown_exact : rdn q11EdgeS002G015082F04AtanRatio = q11EdgeS002G015082F04AtanDown := by
  have hBridge1 : q11EdgeS002G015082F04AtanRatio = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hInt2 : 0 < (34649106560548805074429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26661479083 : Int) * 34649106560548805074429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24443714414666958331393 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((26661479083 : Int)+1) * 34649106560548805074429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10205392145881846743035 rfl
  have hBridge5 : (rdn q11EdgeS002G015082F04AtanRatio) = N3.frac (26661479083) 1099511627776 := root129_rdn_cert (26661479083 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26661479083 : Int) * 1099511627776 = (26661479083 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082F04AtanRatio) = q11EdgeS002G015082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082F04AtanUp_exact : rup q11EdgeS002G015082F04AtanRatio = q11EdgeS002G015082F04AtanUp := by
  have hBridge1 : q11EdgeS002G015082F04AtanRatio = N3.frac (840187958450000000000) (34649106560548805074429) := rfl
  have hInt2 : 0 < (34649106560548805074429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26661479084 : Int)-1) * 34649106560548805074429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24443714414666958331392 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (26661479084 : Int) * 34649106560548805074429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10205392145881846743036 rfl
  have hBridge5 : (rup q11EdgeS002G015082F04AtanRatio) = N3.frac (26661479084) 1099511627776 := root129_rup_cert (26661479084 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F04AtanUp = N3.frac (6665369771) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26661479084 : Int) * 274877906944 = (6665369771 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082F04AtanRatio) = q11EdgeS002G015082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082F04AtanH0 : Rat := ((8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G015082F04AtanH1 : Rat := ((2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G015082F04AtanH2 : Rat := ((1223911002516698136754601914074723216911024511039407643264983766582275620813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G015082F04AtanH3 : Rat := ((144622524275936224331848607656276073278555021919119 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082F04AtanH4 : Rat := ((13291786505558881703079935 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F04AtanP1 : Rat := ((710834466893246520889 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082F04AtanP2 : Rat := ((505285639323405984162869667628302713350321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082F04AtanP3 : Rat := ((359174448057266533434424400475328409474055685691878886301355369 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082F04AtanP4 : Rat := ((255313577306463119832910390754923408273996453835452796233618770829589638564470803041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082F04AtanP5 : Rat := ((181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082F04AtanP6 : Rat := ((129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082F04AtanH6_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 6 0 = q11EdgeS002G015082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082F04AtanH5_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 5 1 = q11EdgeS002G015082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-710834466893246520889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH6)) = q11EdgeS002G015082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 5 0 q11EdgeS002G015082F04AtanH6 q11EdgeS002G015082F04AtanH5 q11EdgeS002G015082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2196fd251b259db2 : q11EdgeS002G015082F04AtanH4 = N3.frac (13291786505558881703079935) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanH4_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 4 2 = q11EdgeS002G015082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH4 = N3.frac (13291786505558881703079935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2196fd251b259db2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-710834466893246520889 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-710834466893246520889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH5) = N3.frac (-710834466893246520889) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-710834466893246520889 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291786505558881703079935 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH5)) = N3.frac (13291786505558881703079935) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291786505558881703079935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291786505558881703079935 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH5)) = q11EdgeS002G015082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 4 1 q11EdgeS002G015082F04AtanH5 q11EdgeS002G015082F04AtanH4 q11EdgeS002G015082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1027b7db660ede3 : q11EdgeS002G015082F04AtanH3 = N3.frac (144622524275936224331848607656276073278555021919119) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanH3_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 3 3 = q11EdgeS002G015082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH3 = N3.frac (144622524275936224331848607656276073278555021919119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1027b7db660ede3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH4 = N3.frac (13291786505558881703079935) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2196fd251b259db2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-710834466893246520889 : Int) * (13291786505558881703079935 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9448259974737795759455826090849381054614262215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH4) = N3.frac (-9448259974737795759455826090849381054614262215) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9448259974737795759455826090849381054614262215 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144622524275936224331848607656276073278555021919119 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH4)) = N3.frac (144622524275936224331848607656276073278555021919119) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144622524275936224331848607656276073278555021919119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144622524275936224331848607656276073278555021919119 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH4)) = q11EdgeS002G015082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 3 2 q11EdgeS002G015082F04AtanH4 q11EdgeS002G015082F04AtanH3 q11EdgeS002G015082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1e754ef929b39523 : q11EdgeS002G015082F04AtanH2 = N3.frac (1223911002516698136754601914074723216911024511039407643264983766582275620813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanH2_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 2 4 = q11EdgeS002G015082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH2 = N3.frac (1223911002516698136754601914074723216911024511039407643264983766582275620813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e754ef929b39523
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH3 = N3.frac (144622524275936224331848607656276073278555021919119) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1027b7db660ede3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-710834466893246520889 : Int) * (144622524275936224331848607656276073278555021919119 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-102802674944440729324650788023862911484365899079258942657866182701976791 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH3) = N3.frac (-102802674944440729324650788023862911484365899079258942657866182701976791) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-102802674944440729324650788023862911484365899079258942657866182701976791 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223911002516698136754601914074723216911024511039407643264983766582275620813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH3)) = N3.frac (1223911002516698136754601914074723216911024511039407643264983766582275620813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223911002516698136754601914074723216911024511039407643264983766582275620813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223911002516698136754601914074723216911024511039407643264983766582275620813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH3)) = q11EdgeS002G015082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 2 3 q11EdgeS002G015082F04AtanH3 q11EdgeS002G015082F04AtanH2 q11EdgeS002G015082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc4bf9cb2c112c7f : q11EdgeS002G015082F04AtanH1 = N3.frac (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanH1_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 1 5 = q11EdgeS002G015082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH1 = N3.frac (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc4bf9cb2c112c7f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH2 = N3.frac (1223911002516698136754601914074723216911024511039407643264983766582275620813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1e754ef929b39523
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-710834466893246520889 : Int) * (1223911002516698136754601914074723216911024511039407643264983766582275620813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-869998124998736020998961158417760659298176912899015171011136482739062118204107901321694847662757 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH2) = N3.frac (-869998124998736020998961158417760659298176912899015171011136482739062118204107901321694847662757) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-869998124998736020998961158417760659298176912899015171011136482739062118204107901321694847662757 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH2)) = N3.frac (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH2)) = q11EdgeS002G015082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 1 4 q11EdgeS002G015082F04AtanH2 q11EdgeS002G015082F04AtanH1 q11EdgeS002G015082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7903c73503ceb9f4 : q11EdgeS002G015082F04AtanH0 = N3.frac (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanH0_exact : hsum (-q11EdgeS002G015082F04AtanDown ^ 2) 0 6 = q11EdgeS002G015082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge8 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (-710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F04AtanH0 = N3.frac (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7903c73503ceb9f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F04AtanH1 = N3.frac (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc4bf9cb2c112c7f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-710834466893246520889 : Int) * (2466195028363652409145251109467414931706825546409034934117821920551924721158435727375199515564082523 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1753056428241651842983959278008076157168283483296516018833323988195427591380322485511475688520868352236492637999039322947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH1) = N3.frac (-1753056428241651842983959278008076157168283483296516018833323988195427591380322485511475688520868352236492637999039322947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1753056428241651842983959278008076157168283483296516018833323988195427591380322485511475688520868352236492637999039322947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH1)) = N3.frac (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F04AtanDown ^ 2)) * q11EdgeS002G015082F04AtanH1)) = q11EdgeS002G015082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F04AtanDown ^ 2) 0 5 q11EdgeS002G015082F04AtanH1 q11EdgeS002G015082F04AtanH0 q11EdgeS002G015082F04AtanH1_exact hBridge33
theorem q11EdgeS002G015082F04AtanP0_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_975d194625165fbf : q11EdgeS002G015082F04AtanP1 = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP1_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP1 = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_975d194625165fbf
  have hBridge2 : q11EdgeS002G015082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP0 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710834466893246520889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (710834466893246520889 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP0 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 0 q11EdgeS002G015082F04AtanP0 q11EdgeS002G015082F04AtanP1 q11EdgeS002G015082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d672b012183f87d6 : q11EdgeS002G015082F04AtanP2 = N3.frac (505285639323405984162869667628302713350321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP2_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP2 = N3.frac (505285639323405984162869667628302713350321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d672b012183f87d6
  have hBridge2 : q11EdgeS002G015082F04AtanP1 = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_975d194625165fbf
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710834466893246520889 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (505285639323405984162869667628302713350321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP1 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (505285639323405984162869667628302713350321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505285639323405984162869667628302713350321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (505285639323405984162869667628302713350321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP1 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 1 q11EdgeS002G015082F04AtanP1 q11EdgeS002G015082F04AtanP2 q11EdgeS002G015082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4b60cf30088d313e : q11EdgeS002G015082F04AtanP3 = N3.frac (359174448057266533434424400475328409474055685691878886301355369) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP3_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP3 = N3.frac (359174448057266533434424400475328409474055685691878886301355369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b60cf30088d313e
  have hBridge2 : q11EdgeS002G015082F04AtanP2 = N3.frac (505285639323405984162869667628302713350321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d672b012183f87d6
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505285639323405984162869667628302713350321 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (359174448057266533434424400475328409474055685691878886301355369 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP2 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (359174448057266533434424400475328409474055685691878886301355369) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359174448057266533434424400475328409474055685691878886301355369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (359174448057266533434424400475328409474055685691878886301355369 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP2 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 2 q11EdgeS002G015082F04AtanP2 q11EdgeS002G015082F04AtanP3 q11EdgeS002G015082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2a055a8faae596c9 : q11EdgeS002G015082F04AtanP4 = N3.frac (255313577306463119832910390754923408273996453835452796233618770829589638564470803041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP4_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP4 = N3.frac (255313577306463119832910390754923408273996453835452796233618770829589638564470803041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a055a8faae596c9
  have hBridge2 : q11EdgeS002G015082F04AtanP3 = N3.frac (359174448057266533434424400475328409474055685691878886301355369) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b60cf30088d313e
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359174448057266533434424400475328409474055685691878886301355369 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (255313577306463119832910390754923408273996453835452796233618770829589638564470803041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP3 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (255313577306463119832910390754923408273996453835452796233618770829589638564470803041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255313577306463119832910390754923408273996453835452796233618770829589638564470803041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (255313577306463119832910390754923408273996453835452796233618770829589638564470803041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP3 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 3 q11EdgeS002G015082F04AtanP3 q11EdgeS002G015082F04AtanP4 q11EdgeS002G015082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_465a14bb41c52df5 : q11EdgeS002G015082F04AtanP5 = N3.frac (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP5_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP5 = N3.frac (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_465a14bb41c52df5
  have hBridge2 : q11EdgeS002G015082F04AtanP4 = N3.frac (255313577306463119832910390754923408273996453835452796233618770829589638564470803041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a055a8faae596c9
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255313577306463119832910390754923408273996453835452796233618770829589638564470803041 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP4 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP4 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 4 q11EdgeS002G015082F04AtanP4 q11EdgeS002G015082F04AtanP5 q11EdgeS002G015082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3485e1880031ce9d : q11EdgeS002G015082F04AtanP6 = N3.frac (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanP6_exact : (q11EdgeS002G015082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G015082F04AtanP6 = N3.frac (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3485e1880031ce9d
  have hBridge2 : q11EdgeS002G015082F04AtanP5 = N3.frac (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_465a14bb41c52df5
  have hBridge3 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26661479083 : Int) * (26661479083 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (710834466893246520889 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F04AtanDown ^ 2) = (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanDown) := pow_two q11EdgeS002G015082F04AtanDown
  have hBridge10 : (q11EdgeS002G015082F04AtanDown ^ 2) = N3.frac (710834466893246520889) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181485690615247394799843792362663219336479095636431189115372920529894337630004154795516940247793211223449 : Int) * (710834466893246520889 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F04AtanP5 * (q11EdgeS002G015082F04AtanDown ^ 2)) = N3.frac (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F04AtanP5 * (q11EdgeS002G015082F04AtanDown ^ 2)) = q11EdgeS002G015082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F04AtanDown ^ 2) 5 q11EdgeS002G015082F04AtanP5 q11EdgeS002G015082F04AtanP6 q11EdgeS002G015082F04AtanP5_exact hBridge19
def q11EdgeS002G015082F04AtanSeries : QI := ⟨((3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Rat) / (45045 * 2 ^ 520)), ((3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F04AtanShifted : QI := ⟨((3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Rat) / (45045 * 2 ^ 520)), ((3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F04AtanPositive : QI := ⟨((4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G015082F04AtanValue : QI := ⟨((1700452570799 : Rat) / 1099511627776), ((1700452570801 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_92fd80969f224d8d : q11EdgeS002G015082F04AtanSeries.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_21a97e3dc20e045b : q11EdgeS002G015082F04AtanSeries.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanSeries_exact : atser q11EdgeS002G015082F04AtanRatio = q11EdgeS002G015082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082F04AtanRatio q11EdgeS002G015082F04AtanDown q11EdgeS002G015082F04AtanUp q11EdgeS002G015082F04AtanH0 q11EdgeS002G015082F04AtanP6 q11EdgeS002G015082F04AtanSeries
    q11EdgeS002G015082F04AtanDown_exact q11EdgeS002G015082F04AtanUp_exact q11EdgeS002G015082F04AtanH0_exact q11EdgeS002G015082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04AtanDown = N3.frac (26661479083) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082F04AtanUp = N3.frac (6665369771) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G015082F04AtanH0 = N3.frac (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_7903c73503ceb9f4
  have hBridge7 : q11EdgeS002G015082F04AtanP6 = N3.frac (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3485e1880031ce9d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26661479083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26661479083 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26661479083 : Int) * (8945742771142896611314775971712428068395262288669962955939401346425148582696974416906209673427156717573167998247571025224893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (238506733774724794006600480698641900636662378885672925240163199613256135762742479143731030780890399749739957107322595544590350090413119 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) = N3.frac (238506733774724794006600480698641900636662378885672925240163199613256135762742479143731030780890399749739957107322595544590350090413119) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26661479083 : Int) * (129006284137242055073645312328510085903499622281599757680690383273283945414778908358634948424704507069049360078492926425126161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) = N3.frac (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat)) = N3.frac (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((238506733774724794006600480698641900636662378885672925240163199613256135762742479143731030780890399749739957107322595544590350090413119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) - ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat))) = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((238506733774724794006600480698641900636662378885672925240163199613256135762742479143731030780890399749739957107322595544590350090413119 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3439498346100633752653928519207573679870688335959272675181595246639912983395841624273319539858043015677285150427274396046959107137590363 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3748380331958825290478104504536492052565349903773408266837757289408033817760809499950539667989777187919898492165241996666106355696640504527350690603588400006067 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) + ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat))) = N3.frac (3748380331958825290478104504536492052565349903773408266837757289408033817760809499950539667989777187919898492165241996666106355696640504527350690603588400006067) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6665369771 : Int) * 1099511627776 - (26661479083 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082F04AtanUp - q11EdgeS002G015082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3748380331958825290478104504536492052565349903773408266837757289408033817760809499950539667989777187919898492165241996666106355696640504527350690603588400006067 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) + ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F04AtanUp - q11EdgeS002G015082F04AtanDown)) = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082F04AtanSeries.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92fd80969f224d8d
  have hBridge52 : q11EdgeS002G015082F04AtanSeries.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a97e3dc20e045b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) - ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat))) = q11EdgeS002G015082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanH0) + ((q11EdgeS002G015082F04AtanDown * q11EdgeS002G015082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F04AtanUp - q11EdgeS002G015082F04AtanDown)) = q11EdgeS002G015082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ecb78eb3255015c1 : q11EdgeS002G015082F04AtanShifted.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8f6f7b03ced31da7 : q11EdgeS002G015082F04AtanShifted.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanShifted_exact : atanS q11EdgeS002G015082F04AtanReduced = q11EdgeS002G015082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082F04AtanReduced q11EdgeS002G015082F04AtanRatio q11EdgeS002G015082F04AtanIndex q11EdgeS002G015082F04AtanSeries q11EdgeS002G015082F04AtanShifted
    q11EdgeS002G015082F04AtanIndex_exact q11EdgeS002G015082F04AtanRatio_exact q11EdgeS002G015082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04AtanSeries.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92fd80969f224d8d
  have hBridge5 : q11EdgeS002G015082F04AtanSeries.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21a97e3dc20e045b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082F04AtanSeries.lo) = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082F04AtanSeries.hi) = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082F04AtanShifted.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecb78eb3255015c1
  have hBridge17 : q11EdgeS002G015082F04AtanShifted.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6f7b03ced31da7
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082F04AtanSeries.lo) = q11EdgeS002G015082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082F04AtanSeries.hi) = q11EdgeS002G015082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6faa7570424a563c : q11EdgeS002G015082F04AtanPositive.lo = N3.frac (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1c7965e36f96627c : q11EdgeS002G015082F04AtanPositive.hi = N3.frac (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F04AtanPositive_exact : atanP q11EdgeS002G015082F04AtanMagnitude = q11EdgeS002G015082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082F04AtanMagnitude q11EdgeS002G015082F04AtanReduced q11EdgeS002G015082F04AtanShifted q11EdgeS002G015082F04AtanPositive
    q11EdgeS002G015082F04AtanReduced_exact q11EdgeS002G015082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04AtanMagnitude = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (34649106560548805074429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33808918602098805074428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082F04AtanShifted.lo = N3.frac (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ecb78eb3255015c1
  have hBridge24 : q11EdgeS002G015082F04AtanShifted.hi = N3.frac (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8f6f7b03ced31da7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3748380332099444453927088374599076099781383080015853870174100914898484543007134369925676010348096376332393488006136400778470117024965958591824231415210240983987 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F04AtanShifted.hi) = N3.frac (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3748380331958825290454268780998014660659458179135299781236253419239836058121801044891325071014844005463684387754025758567462769604179492962745263991124898790477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F04AtanShifted.lo) = N3.frac (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082F04AtanPositive.lo = N3.frac (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6faa7570424a563c
  have hBridge46 : q11EdgeS002G015082F04AtanPositive.hi = N3.frac (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c7965e36f96627c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F04AtanShifted.hi) = q11EdgeS002G015082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F04AtanShifted.lo) = q11EdgeS002G015082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082F04AtanValue_exact : atanI q11EdgeS002G015082F04AtanArgument = q11EdgeS002G015082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082F04AtanArgument q11EdgeS002G015082F04AtanMagnitude q11EdgeS002G015082F04AtanPositive q11EdgeS002G015082F04AtanValue
    q11EdgeS002G015082F04AtanMagnitude_exact q11EdgeS002G015082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04AtanArgument = N3.frac (34649106560548805074429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (34649106560548805074429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34649106560548805074429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F04AtanPositive.lo = N3.frac (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6faa7570424a563c
  have hBridge10 : q11EdgeS002G015082F04AtanPositive.hi = N3.frac (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c7965e36f96627c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700452570799 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1952417102976537806078024385527215487427121918672393197008502531432482229586546522421609617599300288788950964098983937254274954849183316071793294519491508160112748749737951232 rfl
  have hInt13 : (4560779914675187985124707548994575584868449904308299719876542882820743131783612114542609021984204758041239603175527795075693797708016862070926060040421890177116421354876468057 : Int) * 1099511627776 < ((1700452570799 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 996580495677096404616858212344768588804850900607803871836994662085324707594424784072728408577106766388282849631534930717928871573004834529950375985777330239887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G015082F04AtanPositive.lo) = N3.frac (1700452570799) 1099511627776 := root129_rdn_cert (1700452570799 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700452570801 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1952417119688694908995536264525518474806911013256884175831051990699023606493984532881134041625138520174841618534904869422998805762530619941183117891572590265878453218101428223 rfl
  have hInt17 : (4560779914677870082831423735901438220016504488899537884446733346428455619296215251393574196107465654972665858359436232676466428939083749044398357085132114953286264890508280999 : Int) * 1099511627776 ≤ (1700452570801 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 996580478964939301699346333346465601425061806023312893014445202818783330686986773613203984551268535002392195195613998549205020659657530660560552613696248134121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G015082F04AtanPositive.hi) = N3.frac (1700452570801) 1099511627776 := root129_rup_cert (1700452570801 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082F04AtanValue.lo = N3.frac (1700452570799) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082F04AtanValue.hi = N3.frac (1700452570801) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700452570799 : Int) * 1099511627776 = (1700452570799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082F04AtanPositive.lo) = q11EdgeS002G015082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700452570801 : Int) * 1099511627776 = (1700452570801 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082F04AtanPositive.hi) = q11EdgeS002G015082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082F04 : EV := ⟨⟨((1834515793671 : Rat) / 274877906944), ((917257896867 : Rat) / 137438953472)⟩, ⟨((4245781573811 : Rat) / 2199023255552), ((1061445393471 : Rat) / 549755813888)⟩, ⟨((1700452570799 : Rat) / 1099511627776), ((1700452570801 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082F04AtU_exact : edge q11EdgeS002G015082F04U q11EdgeS002G015082Y = q11EdgeS002G015082F04 := by
  refine q11Edge082_exact q11EdgeS002G015082F04U q11EdgeS002G015082Y q11EdgeS002G015082F04LogArgument q11EdgeS002G015082F04AtanArgument q11EdgeS002G015082F04LogValue q11EdgeS002G015082F04AtanValue q11EdgeS002G015082F04
    q11EdgeS002G015082F04LogArgument_exact q11EdgeS002G015082F04AtanArgument_exact q11EdgeS002G015082F04LogValue_exact q11EdgeS002G015082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F04U = N3.frac (34649106560548805074429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (34649106560548805074429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34649106560548805074429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082F04LogValue.lo = N3.frac (4245781573811) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G015082F04LogValue.hi = N3.frac (1061445393471) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4245781573811 : Int) * (2199023255552 : Int) = (4245781573811 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) = N3.frac (4245781573811) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061445393471 : Int) * (549755813888 : Int) = (1061445393471 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) = N3.frac (1061445393471) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082F04AtanValue.lo = N3.frac (1700452570799) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082F04AtanValue.hi = N3.frac (1700452570801) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4245781573811 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2046758318259 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) - (1 : Rat)) = N3.frac (2046758318259) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34649106560548805074429 : Int) * (2046758318259 : Int) * (11054319011224649120086973480960000 : Int) = (70918347073045756030230305364699111 : Int) * 5026922286208286605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) - (1 : Rat))) = N3.frac (70918347073045756030230305364699111) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1700452570799 : Int) * (8636186727519257125067948032 : Int) = (2232343396719790461408671875 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.lo) = N3.frac (2232343396719790461408671875) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11054319011224649120086973480960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70918347073045756030230305364699111 : Int) * 8636186727519257125067948032 + (2232343396719790461408671875 : Int) * 11054319011224649120086973480960000) * (11054319011224649120086973480960000 : Int) = (73775746620847087820833405364699111 : Int) * 11054319011224649120086973480960000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.lo)) = N3.frac (73775746620847087820833405364699111) (11054319011224649120086973480960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061445393471 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511689579583 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) - (1 : Rat)) = N3.frac (511689579583) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34649106560548805074429 : Int) * (511689579583 : Int) * (2763579752806162280021743370240000 : Int) = (17729586768893785202287592033783107 : Int) * 5026922286208286605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) - (1 : Rat))) = N3.frac (17729586768893785202287592033783107) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1700452570801 : Int) * (8636186727519257125067948032 : Int) = (2232343396722416048778828125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.hi) = N3.frac (2232343396722416048778828125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2763579752806162280021743370240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17729586768893785202287592033783107 : Int) * 8636186727519257125067948032 + (2232343396722416048778828125 : Int) * 2763579752806162280021743370240000) * (2763579752806162280021743370240000 : Int) = (18443936655844958337896817033783107 : Int) * 2763579752806162280021743370240000 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.hi)) = N3.frac (18443936655844958337896817033783107) (2763579752806162280021743370240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11054319011224649120086973480960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7338063174684 : Int) * 11054319011224649120086973480960000 ≤ (73775746620847087820833405364699111 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 468473014378401570914436053467136 rfl
  have hInt80 : (73775746620847087820833405364699111 : Int) * 1099511627776 < ((7338063174684 : Int)+1) * 11054319011224649120086973480960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10585845996846247549172537427492863 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.lo))) = N3.frac (7338063174684) 1099511627776 := root129_rdn_cert (7338063174684 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2763579752806162280021743370240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7338063174936 : Int)-1) * 2763579752806162280021743370240000 < (18443936655844958337896817033783107 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2654390614640048886986367966380031 rfl
  have hInt84 : (18443936655844958337896817033783107 : Int) * 1099511627776 ≤ (7338063174936 : Int) * 2763579752806162280021743370240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109189138166113393035375403859968 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.hi))) = N3.frac (7338063174936) 1099511627776 := root129_rup_cert (7338063174936 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082F04.g.lo = N3.frac (1834515793671) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7338063174684 : Int) * 274877906944 = (1834515793671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.lo))) = q11EdgeS002G015082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082F04.g.hi = N3.frac (917257896867) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7338063174936 : Int) * 137438953472 = (917257896867 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F04AtanValue.hi))) = q11EdgeS002G015082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082F04.l.lo = N3.frac (4245781573811) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4245781573811 : Int) * 2199023255552 = (4245781573811 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.lo) = q11EdgeS002G015082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082F04.l.hi = N3.frac (1061445393471) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061445393471 : Int) * 549755813888 = (1061445393471 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F04LogValue.hi) = q11EdgeS002G015082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082F04.a.lo = N3.frac (1700452570799) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1700452570799 : Int) * 1099511627776 = (1700452570799 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082F04AtanValue.lo = q11EdgeS002G015082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082F04.a.hi = N3.frac (1700452570801) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1700452570801 : Int) * 1099511627776 = (1700452570801 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082F04AtanValue.hi = q11EdgeS002G015082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082F04_exact : edge (q11EdgeS002G015082X + frequencyEdge 4) q11EdgeS002G015082Y = q11EdgeS002G015082F04 := by
  rw [q11EdgeS002G015082F04U_exact]
  exact q11EdgeS002G015082F04AtU_exact

end Li2Lean.P0.Q11Data
end
