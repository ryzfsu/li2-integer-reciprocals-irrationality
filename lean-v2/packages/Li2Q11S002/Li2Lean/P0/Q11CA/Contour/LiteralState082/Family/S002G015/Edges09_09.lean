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
def q11EdgeS002G015082F00U : Rat := ((14541417415715658654429 : Rat) / 5026922286208286605000)
def q11EdgeS002G015082F00LogArgument : Rat := ((212158736263603043593333322271729126841316041 : Rat) / 25269947671577546949142941369822426025000000)
def q11EdgeS002G015082F00AtanArgument : Rat := ((14541417415715658654429 : Rat) / 840187958450000000000)
theorem q11EdgeS002G015082F00U_exact : q11EdgeS002G015082X + frequencyEdge 0 = q11EdgeS002G015082F00U := by
  have hBridge1 : q11EdgeS002G015082X = N3.frac (12027956272611515351929) (5026922286208286605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027956272611515351929 : Int) * 2 + (1 : Int) * 5026922286208286605000) * (5026922286208286605000 : Int) = (14541417415715658654429 : Int) * 5026922286208286605000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G015082X + frequencyEdge 0) = N3.frac (14541417415715658654429) (5026922286208286605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G015082F00U = N3.frac (14541417415715658654429) (5026922286208286605000) := rfl
  have hInt9 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14541417415715658654429 : Int) * 5026922286208286605000 = (14541417415715658654429 : Int) * 5026922286208286605000 := rfl
  have hBridge12 : (q11EdgeS002G015082X + frequencyEdge 0) = q11EdgeS002G015082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G015082F00LogArgument_exact : q11EdgeS002G015082F00U ^ 2 + q11EdgeS002G015082Y ^ 2 = q11EdgeS002G015082F00LogArgument := by
  have hBridge1 : q11EdgeS002G015082F00U = N3.frac (14541417415715658654429) (5026922286208286605000) := rfl
  have hInt2 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14541417415715658654429 : Int) * (14541417415715658654429 : Int) * (25269947671577546949142941369822426025000000 : Int) = (211452820458078664666930822271729126841316041 : Int) * 5026922286208286605000 * 5026922286208286605000 := rfl
  have hBridge6 : (q11EdgeS002G015082F00U * q11EdgeS002G015082F00U) = N3.frac (211452820458078664666930822271729126841316041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00U ^ 2) = (q11EdgeS002G015082F00U * q11EdgeS002G015082F00U) := pow_two q11EdgeS002G015082F00U
  have hBridge8 : (q11EdgeS002G015082F00U ^ 2) = N3.frac (211452820458078664666930822271729126841316041) (25269947671577546949142941369822426025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((211452820458078664666930822271729126841316041 : Int) * 1010797906863101877965717654792897041 + (28236632220975157056100000000000000 : Int) * 25269947671577546949142941369822426025000000) * (25269947671577546949142941369822426025000000 : Int) = (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 * 1010797906863101877965717654792897041 := rfl
  have hBridge21 : ((q11EdgeS002G015082F00U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G015082F00LogArgument = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := rfl
  have hInt23 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 = (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 := rfl
  have hBridge26 : ((q11EdgeS002G015082F00U ^ 2) + (q11EdgeS002G015082Y ^ 2)) = q11EdgeS002G015082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G015082F00AtanArgument_exact : q11EdgeS002G015082F00U / q11EdgeS002G015082Y = q11EdgeS002G015082F00AtanArgument := by
  have hBridge1 : q11EdgeS002G015082F00U = N3.frac (14541417415715658654429) (5026922286208286605000) := rfl
  have hBridge2 : q11EdgeS002G015082Y = N3.frac (168037591690000000) (1005384457241657321) := rfl
  have hInt3 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (168037591690000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14541417415715658654429 : Int) * 1005384457241657321 * (840187958450000000000 : Int) = (14541417415715658654429 : Int) * 5026922286208286605000 * (168037591690000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G015082F00U / q11EdgeS002G015082Y) = N3.frac (14541417415715658654429) (840187958450000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G015082F00AtanArgument = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hInt10 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14541417415715658654429 : Int) * 840187958450000000000 = (14541417415715658654429 : Int) * 840187958450000000000 := rfl
  have hBridge13 : (q11EdgeS002G015082F00U / q11EdgeS002G015082Y) = q11EdgeS002G015082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G015082F00LogK : Int := 3
def q11EdgeS002G015082F00LogDown : Rat := ((1153895332945 : Rat) / 1099511627776)
def q11EdgeS002G015082F00LogUp : Rat := ((576947666473 : Rat) / 549755813888)
def q11EdgeS002G015082F00LogY : Rat := ((54383705169 : Rat) / 2253406960721)
theorem q11EdgeS002G015082F00LogK_exact : logRed q11EdgeS002G015082F00LogArgument = q11EdgeS002G015082F00LogK := by
  have hBridge1 : q11EdgeS002G015082F00LogArgument = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := rfl
  have hInt2 : (25269947671577546949142941369822426025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-215946569117010232355017236257530314738439 : Int) * 212158736263603043593333322271729126841316041 + (1813021213963818777606068602359926982110138 : Int) * 25269947671577546949142941369822426025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G015082F00LogArgument.num = (212158736263603043593333322271729126841316041 : Int) ∧ q11EdgeS002G015082F00LogArgument.den = (25269947671577546949142941369822426025000000 : Nat) := N3.canonical hInt2 (-215946569117010232355017236257530314738439) (1813021213963818777606068602359926982110138) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 212158736263603043593333322271729126841316041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (212158736263603043593333322271729126841316041 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 212158736263603043593333322271729126841316041 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25269947671577546949142941369822426025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25269947671577546949142941369822426025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25269947671577546949142941369822426025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (202159581372620375593143530958579408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (212158736263603043593333322271729126841316041 : Int) * 1 * (202159581372620375593143530958579408200000000 : Int) = (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS002G015082F00LogArgument / pow2z (3 : Int)) = N3.frac (212158736263603043593333322271729126841316041) (202159581372620375593143530958579408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (202159581372620375593143530958579408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202159581372620375593143530958579408199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (212158736263603043593333322271729126841316041 : Int) * 3 ≤ (4 : Int) * 202159581372620375593143530958579408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172162116699672371592574157019130252276051877 rfl
  have hBridge42 : (q11EdgeS002G015082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (202159581372620375593143530958579408200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 202159581372620375593143530958579408199999999 rfl
  have hInt45 : (2 : Int) * 202159581372620375593143530958579408200000000 ≤ (212158736263603043593333322271729126841316041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232157046045568379593712904898028564123948123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G015082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS002G015082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G015082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 212158736263603043593333322271729126841316041 : Int) - (Nat.log2 25269947671577546949142941369822426025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G015082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS002G015082F00LogDown_exact : rdn (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK) = q11EdgeS002G015082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogArgument = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202159581372620375593143530958579408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212158736263603043593333322271729126841316041 : Int) * 1 * (202159581372620375593143530958579408200000000 : Int) = (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK) = N3.frac (212158736263603043593333322271729126841316041) (202159581372620375593143530958579408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202159581372620375593143530958579408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1153895332945 : Int) * 202159581372620375593143530958579408200000000 ≤ (212158736263603043593333322271729126841316041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111654281872502838107985210286510340969954816 rfl
  have hInt18 : (212158736263603043593333322271729126841316041 : Int) * 1099511627776 < ((1153895332945 : Int)+1) * 202159581372620375593143530958579408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90505299500117537485158320672069067230045183 rfl
  have hBridge19 : (rdn (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK)) = N3.frac (1153895332945) 1099511627776 := root129_rdn_cert (1153895332945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F00LogDown = N3.frac (1153895332945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153895332945 : Int) * 1099511627776 = (1153895332945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK)) = q11EdgeS002G015082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F00LogUp_exact : rup (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK) = q11EdgeS002G015082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G015082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G015082F00LogK]
  have hBridge8 : pow2z q11EdgeS002G015082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogArgument = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := rfl
  have hInt10 : (25269947671577546949142941369822426025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (202159581372620375593143530958579408200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (212158736263603043593333322271729126841316041 : Int) * 1 * (202159581372620375593143530958579408200000000 : Int) = (212158736263603043593333322271729126841316041 : Int) * 25269947671577546949142941369822426025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK) = N3.frac (212158736263603043593333322271729126841316041) (202159581372620375593143530958579408200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (202159581372620375593143530958579408200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1153895332946 : Int)-1) * 202159581372620375593143530958579408200000000 < (212158736263603043593333322271729126841316041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111654281872502838107985210286510340969954815 rfl
  have hInt18 : (212158736263603043593333322271729126841316041 : Int) * 1099511627776 ≤ (1153895332946 : Int) * 202159581372620375593143530958579408200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90505299500117537485158320672069067230045184 rfl
  have hBridge19 : (rup (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK)) = N3.frac (1153895332946) 1099511627776 := root129_rup_cert (1153895332946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G015082F00LogUp = N3.frac (576947666473) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1153895332946 : Int) * 549755813888 = (576947666473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G015082F00LogArgument / pow2z q11EdgeS002G015082F00LogK)) = q11EdgeS002G015082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G015082F00LogY_exact : logCoordinate q11EdgeS002G015082F00LogDown = q11EdgeS002G015082F00LogY := by
  have hBridge1 : q11EdgeS002G015082F00LogDown = N3.frac (1153895332945) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1153895332945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (54383705169 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G015082F00LogDown - (1 : Rat)) = N3.frac (54383705169) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1153895332945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2253406960721 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G015082F00LogDown + (1 : Rat)) = N3.frac (2253406960721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54383705169 : Int) * 1099511627776 * (2253406960721 : Int) = (54383705169 : Int) * 1099511627776 * (2253406960721 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G015082F00LogDown - (1 : Rat)) / (q11EdgeS002G015082F00LogDown + (1 : Rat))) = N3.frac (54383705169) (2253406960721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G015082F00LogDown = ((q11EdgeS002G015082F00LogDown - (1 : Rat)) / (q11EdgeS002G015082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G015082F00LogDown = N3.frac (54383705169) (2253406960721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt23 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54383705169 : Int) * 2253406960721 = (54383705169 : Int) * 2253406960721 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G015082F00LogDown = q11EdgeS002G015082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G015082F00LogH0 : Rat := ((185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556 : Rat) / 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055)
def q11EdgeS002G015082F00LogH1 : Rat := ((36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623 : Rat) / 109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565)
def q11EdgeS002G015082F00LogH2 : Rat := ((1440824883804752077034361358364271796212877918771019494883362432063574158496 : Rat) / 7201127137358235350125397728344267557586033218706821248839217128712865517655)
def q11EdgeS002G015082F00LogH3 : Rat := ((40536846725524958156384390191039717866181258157713 : Rat) / 283629377109176625505267631149064119802221533958091)
def q11EdgeS002G015082F00LogH4 : Rat := ((55882890523375577261105300 : Rat) / 502706450131959589247144259)
def q11EdgeS002G015082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F00LogP1 : Rat := ((2957587387908717318561 : Rat) / 5077842930625854436839841)
def q11EdgeS002G015082F00LogP2 : Rat := ((8747323157116709529274716345266693955110721 : Rat) / 25784488828106965955024330104460374527474684905281)
def q11EdgeS002G015082F00LogP3 : Rat := ((25870972647450243434647245508333547961229240613385669088983392481 : Rat) / 130929584315604279093189049606259410137927876703760386342531220522052100321)
def q11EdgeS002G015082F00LogP4 : Rat := ((76515662415030238585148212517339044620348680136665322183755166352562089267795369139841 : Rat) / 664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961)
def q11EdgeS002G015082F00LogP5 : Rat := ((226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801 : Rat) / 3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201)
def q11EdgeS002G015082F00LogP6 : Rat := ((669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361 : Rat) / 17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041)
theorem q11EdgeS002G015082F00LogH6_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 6 0 = q11EdgeS002G015082F00LogH6 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G015082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G015082F00LogH5_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 5 1 = q11EdgeS002G015082F00LogH5 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5077842930625854436839841 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH6)) = q11EdgeS002G015082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 5 0 q11EdgeS002G015082F00LogH6 q11EdgeS002G015082F00LogH5 q11EdgeS002G015082F00LogH6_exact hBridge32
theorem q11EdgeS002G015082F00LogH4_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 4 2 = q11EdgeS002G015082F00LogH4 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH4 = N3.frac (55882890523375577261105300) (502706450131959589247144259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55856272236884398805238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (1 : Int) * (55856272236884398805238251 : Int) = (2957587387908717318561 : Int) * 5077842930625854436839841 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH5) = N3.frac (2957587387908717318561) (55856272236884398805238251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55856272236884398805238251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (502706450131959589247144259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55856272236884398805238251 + (2957587387908717318561 : Int) * 9) * (502706450131959589247144259 : Int) = (55882890523375577261105300 : Int) * 9 * 55856272236884398805238251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH5)) = N3.frac (55882890523375577261105300) (502706450131959589247144259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (502706450131959589247144259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (502706450131959589247144259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55882890523375577261105300 : Int) * 502706450131959589247144259 = (55882890523375577261105300 : Int) * 502706450131959589247144259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH5)) = q11EdgeS002G015082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 4 1 q11EdgeS002G015082F00LogH5 q11EdgeS002G015082F00LogH4 q11EdgeS002G015082F00LogH5_exact hBridge32
theorem q11EdgeS002G015082F00LogH3_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 3 3 = q11EdgeS002G015082F00LogH3 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH3 = N3.frac (40536846725524958156384390191039717866181258157713) (283629377109176625505267631149064119802221533958091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH4 = N3.frac (55882890523375577261105300) (502706450131959589247144259) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (502706450131959589247144259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (55882890523375577261105300 : Int) * (283629377109176625505267631149064119802221533958091 : Int) = (18364281356868798489014312601986465863896163700 : Int) * 5077842930625854436839841 * 502706450131959589247144259 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH4) = N3.frac (18364281356868798489014312601986465863896163700) (283629377109176625505267631149064119802221533958091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 283629377109176625505267631149064119802221533958091 + (18364281356868798489014312601986465863896163700 : Int) * 7) * (283629377109176625505267631149064119802221533958091 : Int) = (40536846725524958156384390191039717866181258157713 : Int) * 7 * 283629377109176625505267631149064119802221533958091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH4)) = N3.frac (40536846725524958156384390191039717866181258157713) (283629377109176625505267631149064119802221533958091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40536846725524958156384390191039717866181258157713 : Int) * 283629377109176625505267631149064119802221533958091 = (40536846725524958156384390191039717866181258157713 : Int) * 283629377109176625505267631149064119802221533958091 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH4)) = q11EdgeS002G015082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 3 2 q11EdgeS002G015082F00LogH4 q11EdgeS002G015082F00LogH3 q11EdgeS002G015082F00LogH4_exact hBridge32
theorem q11EdgeS002G015082F00LogH2_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 2 4 = q11EdgeS002G015082F00LogH2 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH2 = N3.frac (1440824883804752077034361358364271796212877918771019494883362432063574158496) (7201127137358235350125397728344267557586033218706821248839217128712865517655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH3 = N3.frac (40536846725524958156384390191039717866181258157713) (283629377109176625505267631149064119802221533958091) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (283629377109176625505267631149064119802221533958091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1440225427471647070025079545668853511517206643741364249767843425742573103531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (40536846725524958156384390191039717866181258157713 : Int) * (1440225427471647070025079545668853511517206643741364249767843425742573103531 : Int) = (119891266621001401856362539083656939134255005931049023103801264200210993 : Int) * 5077842930625854436839841 * 283629377109176625505267631149064119802221533958091 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH3) = N3.frac (119891266621001401856362539083656939134255005931049023103801264200210993) (1440225427471647070025079545668853511517206643741364249767843425742573103531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1440225427471647070025079545668853511517206643741364249767843425742573103531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7201127137358235350125397728344267557586033218706821248839217128712865517655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1440225427471647070025079545668853511517206643741364249767843425742573103531 + (119891266621001401856362539083656939134255005931049023103801264200210993 : Int) * 5) * (7201127137358235350125397728344267557586033218706821248839217128712865517655 : Int) = (1440824883804752077034361358364271796212877918771019494883362432063574158496 : Int) * 5 * 1440225427471647070025079545668853511517206643741364249767843425742573103531 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH3)) = N3.frac (1440824883804752077034361358364271796212877918771019494883362432063574158496) (7201127137358235350125397728344267557586033218706821248839217128712865517655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7201127137358235350125397728344267557586033218706821248839217128712865517655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7201127137358235350125397728344267557586033218706821248839217128712865517655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1440824883804752077034361358364271796212877918771019494883362432063574158496 : Int) * 7201127137358235350125397728344267557586033218706821248839217128712865517655 = (1440824883804752077034361358364271796212877918771019494883362432063574158496 : Int) * 7201127137358235350125397728344267557586033218706821248839217128712865517655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH3)) = q11EdgeS002G015082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 2 3 q11EdgeS002G015082F00LogH3 q11EdgeS002G015082F00LogH2 q11EdgeS002G015082F00LogH3_exact hBridge32
theorem q11EdgeS002G015082F00LogH1_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 1 5 = q11EdgeS002G015082F00LogH1 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH1 = N3.frac (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623) (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH2 = N3.frac (1440824883804752077034361358364271796212877918771019494883362432063574158496) (7201127137358235350125397728344267557586033218706821248839217128712865517655) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7201127137358235350125397728344267557586033218706821248839217128712865517655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (1440824883804752077034361358364271796212877918771019494883362432063574158496 : Int) * (36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855 : Int) = (4261365504525977838625898222010417378550936755247943256280590969167537082023243129142257136644256 : Int) * 5077842930625854436839841 * 7201127137358235350125397728344267557586033218706821248839217128712865517655 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH2) = N3.frac (4261365504525977838625898222010417378550936755247943256280590969167537082023243129142257136644256) (36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855 + (4261365504525977838625898222010417378550936755247943256280590969167537082023243129142257136644256 : Int) * 3) * (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 : Int) = (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623 : Int) * 3 * 36566192526972511619073760199485070682549853586012058372593623390246563524083738736241159756792892855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH2)) = N3.frac (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623) (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623 : Int) * 109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 = (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623 : Int) * 109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH2)) = q11EdgeS002G015082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 1 4 q11EdgeS002G015082F00LogH2 q11EdgeS002G015082F00LogH1 q11EdgeS002G015082F00LogH2_exact hBridge32
theorem q11EdgeS002G015082F00LogH0_exact : hsum (q11EdgeS002G015082F00LogY ^ 2) 0 6 = q11EdgeS002G015082F00LogH0 := by
  have hBridge1 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt2 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge6 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge8 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G015082F00LogH0 = N3.frac (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556) (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G015082F00LogH1 = N3.frac (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623) (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565) := rfl
  have hInt19 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2957587387908717318561 : Int) * (36578976623486089552589637894151101934685506396277802202362465163154066135329808465628586528202825623 : Int) * (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) = (36061839974743418661230455738983770698314698541596614757681342419116174260690138319629963412903507907867419067825341429501 : Int) * 5077842930625854436839841 * 109698577580917534857221280598455212047649560758036175117780870170739690572251216208723479270378678565 := rfl
  have hBridge23 : ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH1) = N3.frac (36061839974743418661230455738983770698314698541596614757681342419116174260690138319629963412903507907867419067825341429501) (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 + (36061839974743418661230455738983770698314698541596614757681342419116174260690138319629963412903507907867419067825341429501 : Int) * 1) * (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) = (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556 : Int) * 1 * 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH1)) = N3.frac (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556) (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556 : Int) * 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 = (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556 : Int) * 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G015082F00LogY ^ 2) * q11EdgeS002G015082F00LogH1)) = q11EdgeS002G015082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 0 5 q11EdgeS002G015082F00LogH1 q11EdgeS002G015082F00LogH0 q11EdgeS002G015082F00LogH1_exact hBridge32
theorem q11EdgeS002G015082F00LogP0_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F00LogP0 := by
  have hBridge1 : q11EdgeS002G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G015082F00LogP1_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F00LogP1 := by
  have hBridge1 : q11EdgeS002G015082F00LogP1 = N3.frac (2957587387908717318561) (5077842930625854436839841) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2957587387908717318561 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 1 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP0 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2957587387908717318561 : Int) * 5077842930625854436839841 = (2957587387908717318561 : Int) * 5077842930625854436839841 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP0 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 0 q11EdgeS002G015082F00LogP0 q11EdgeS002G015082F00LogP1 q11EdgeS002G015082F00LogP0_exact hBridge19
theorem q11EdgeS002G015082F00LogP2_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F00LogP2 := by
  have hBridge1 : q11EdgeS002G015082F00LogP2 = N3.frac (8747323157116709529274716345266693955110721) (25784488828106965955024330104460374527474684905281) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP1 = N3.frac (2957587387908717318561) (5077842930625854436839841) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25784488828106965955024330104460374527474684905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2957587387908717318561 : Int) * (2957587387908717318561 : Int) * (25784488828106965955024330104460374527474684905281 : Int) = (8747323157116709529274716345266693955110721 : Int) * 5077842930625854436839841 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP1 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (8747323157116709529274716345266693955110721) (25784488828106965955024330104460374527474684905281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25784488828106965955024330104460374527474684905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25784488828106965955024330104460374527474684905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8747323157116709529274716345266693955110721 : Int) * 25784488828106965955024330104460374527474684905281 = (8747323157116709529274716345266693955110721 : Int) * 25784488828106965955024330104460374527474684905281 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP1 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 1 q11EdgeS002G015082F00LogP1 q11EdgeS002G015082F00LogP2 q11EdgeS002G015082F00LogP1_exact hBridge19
theorem q11EdgeS002G015082F00LogP3_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F00LogP3 := by
  have hBridge1 : q11EdgeS002G015082F00LogP3 = N3.frac (25870972647450243434647245508333547961229240613385669088983392481) (130929584315604279093189049606259410137927876703760386342531220522052100321) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP2 = N3.frac (8747323157116709529274716345266693955110721) (25784488828106965955024330104460374527474684905281) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (25784488828106965955024330104460374527474684905281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130929584315604279093189049606259410137927876703760386342531220522052100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8747323157116709529274716345266693955110721 : Int) * (2957587387908717318561 : Int) * (130929584315604279093189049606259410137927876703760386342531220522052100321 : Int) = (25870972647450243434647245508333547961229240613385669088983392481 : Int) * 25784488828106965955024330104460374527474684905281 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP2 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (25870972647450243434647245508333547961229240613385669088983392481) (130929584315604279093189049606259410137927876703760386342531220522052100321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130929584315604279093189049606259410137927876703760386342531220522052100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130929584315604279093189049606259410137927876703760386342531220522052100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25870972647450243434647245508333547961229240613385669088983392481 : Int) * 130929584315604279093189049606259410137927876703760386342531220522052100321 = (25870972647450243434647245508333547961229240613385669088983392481 : Int) * 130929584315604279093189049606259410137927876703760386342531220522052100321 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP2 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 2 q11EdgeS002G015082F00LogP2 q11EdgeS002G015082F00LogP3 q11EdgeS002G015082F00LogP2_exact hBridge19
theorem q11EdgeS002G015082F00LogP4_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F00LogP4 := by
  have hBridge1 : q11EdgeS002G015082F00LogP4 = N3.frac (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841) (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP3 = N3.frac (25870972647450243434647245508333547961229240613385669088983392481) (130929584315604279093189049606259410137927876703760386342531220522052100321) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (130929584315604279093189049606259410137927876703760386342531220522052100321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25870972647450243434647245508333547961229240613385669088983392481 : Int) * (2957587387908717318561 : Int) * (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 : Int) = (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841 : Int) * 130929584315604279093189049606259410137927876703760386342531220522052100321 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP3 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841) (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841 : Int) * 664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 = (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841 : Int) * 664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP3 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 3 q11EdgeS002G015082F00LogP3 q11EdgeS002G015082F00LogP4 q11EdgeS002G015082F00LogP3_exact hBridge19
theorem q11EdgeS002G015082F00LogP5_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F00LogP5 := by
  have hBridge1 : q11EdgeS002G015082F00LogP5 = N3.frac (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801) (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP4 = N3.frac (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841) (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76515662415030238585148212517339044620348680136665322183755166352562089267795369139841 : Int) * (2957587387908717318561 : Int) * (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 : Int) = (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801 : Int) * 664839864126772938528613821808819466955451883382037424956247698004482973165158886113475631941688961 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP4 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801) (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801 : Int) * 3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 = (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801 : Int) * 3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP4 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 4 q11EdgeS002G015082F00LogP4 q11EdgeS002G015082F00LogP5 q11EdgeS002G015082F00LogP4_exact hBridge19
theorem q11EdgeS002G015082F00LogP6_exact : (q11EdgeS002G015082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F00LogP6 := by
  have hBridge1 : q11EdgeS002G015082F00LogP6 = N3.frac (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361) (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041) := rfl
  have hBridge2 : q11EdgeS002G015082F00LogP5 = N3.frac (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801) (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201) := rfl
  have hBridge3 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hInt4 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge8 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge10 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge9.trans hBridge8
  have hInt11 : (3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226301758136174500440740046777705439329291972260611578001611570895521574034430361576697704482276482553888801 : Int) * (2957587387908717318561 : Int) * (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 : Int) = (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361 : Int) * 3375952404054387568374584184043175126702882739025628952856024402959177394315655811759654049567325190573932547779620994695201 * 5077842930625854436839841 := rfl
  have hBridge15 : (q11EdgeS002G015082F00LogP5 * (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361) (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361 : Int) * 17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 = (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361 : Int) * 17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 := rfl
  have hBridge19 : (q11EdgeS002G015082F00LogP5 * (q11EdgeS002G015082F00LogY ^ 2)) = q11EdgeS002G015082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00LogY ^ 2) 5 q11EdgeS002G015082F00LogP5 q11EdgeS002G015082F00LogP6 q11EdgeS002G015082F00LogP5_exact hBridge19
def q11EdgeS002G015082F00LogPositive : QI := ⟨((292431458875 : Rat) / 137438953472), ((1169725835501 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082F00LogPositive_exact : logPos q11EdgeS002G015082F00LogArgument q11EdgeS002G015082F00LogK = q11EdgeS002G015082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G015082F00LogArgument q11EdgeS002G015082F00LogK q11EdgeS002G015082F00LogDown q11EdgeS002G015082F00LogUp q11EdgeS002G015082F00LogY q11EdgeS002G015082F00LogH0 q11EdgeS002G015082F00LogP6 q11EdgeS002G015082F00LogPositive
    q11EdgeS002G015082F00LogDown_exact q11EdgeS002G015082F00LogUp_exact q11EdgeS002G015082F00LogY_exact q11EdgeS002G015082F00LogH0_exact q11EdgeS002G015082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00LogDown = N3.frac (1153895332945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082F00LogUp = N3.frac (576947666473) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082F00LogY = N3.frac (54383705169) (2253406960721) := rfl
  have hBridge7 : q11EdgeS002G015082F00LogH0 = N3.frac (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556) (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055) := rfl
  have hBridge8 : q11EdgeS002G015082F00LogP6 = N3.frac (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361) (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1153895332945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1153895332944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G015082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2253406960721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253406960720 rfl
  have hInt15 : (0 : Int) * 2253406960721 ≤ (54383705169 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54383705169 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G015082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54383705169 : Int) * (185713444062966059679263360578113615739356865344951189021839023505173872861621759785100602689615788989474157546946980049665556 : Int) * (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) = (10099785187839919661250717304784268272553741714595858946459682956484236847788328119347851975676273486290879028377820839095936574558458964 : Int) * 2253406960721 * 185677382222991316260602130122374631968658550646409592407081342162754756687361069646780972726202885481566290127879154708236055 := rfl
  have hBridge21 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0) = N3.frac (10099785187839919661250717304784268272553741714595858946459682956484236847788328119347851975676273486290879028377820839095936574558458964) (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (10099785187839919661250717304784268272553741714595858946459682956484236847788328119347851975676273486290879028377820839095936574558458964 : Int) * (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) = (20199570375679839322501434609568536545107483429191717892919365912968473695576656238695703951352546972581758056755641678191873149116917928 : Int) * 1 * 418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) = N3.frac (20199570375679839322501434609568536545107483429191717892919365912968473695576656238695703951352546972581758056755641678191873149116917928) (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38629155125494770500163531577458183414740635289776404745476338492684132215771620542007769824173736890802555123189962370362843339321520557230690690690908791852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54383705169 : Int) * (669307225725118657773703160430424608151893872061957351339059194393426263791467255369184164751696712006525341613553715427687335361 : Int) * (38629155125494770500163531577458183414740635289776404745476338492684132215771620542007769824173736890802555123189962370362843339321520557230690690690908791852561 : Int) = (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 2253406960721 * 17142556049056930040188339978537383362930228051263190524855562762734730997653384141806183050899726923317859997857548692362053737567438689567448303041 := rfl
  have hBridge31 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) = N3.frac (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009) (38629155125494770500163531577458183414740635289776404745476338492684132215771620542007769824173736890802555123189962370362843339321520557230690690690908791852561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2253406960721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (54383705169 : Int) * (54383705169 : Int) * (5077842930625854436839841 : Int) = (2957587387908717318561 : Int) * 2253406960721 * 2253406960721 := rfl
  have hBridge36 : (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) = N3.frac (2957587387908717318561) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G015082F00LogY ^ 2) = (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogY) := pow_two q11EdgeS002G015082F00LogY
  have hBridge38 : (q11EdgeS002G015082F00LogY ^ 2) = N3.frac (2957587387908717318561) (5077842930625854436839841) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5077842930625854436839841 - (2957587387908717318561 : Int) * 1) * (5077842930625854436839841 : Int) = (5074885343237945719521280 : Int) * 1 * 5077842930625854436839841 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2)) = N3.frac (5074885343237945719521280) (5077842930625854436839841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38629155125494770500163531577458183414740635289776404745476338492684132215771620542007769824173736890802555123189962370362843339321520557230690690690908791852561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5077842930625854436839841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38606655591033854970395369769570140027083919642352817809611118367240099765993473444666257680789137887517663669947387341017009742506023289573375815581615133818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5074885343237945719521280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 5077842930625854436839841 * (38606655591033854970395369769570140027083919642352817809611118367240099765993473444666257680789137887517663669947387341017009742506023289573375815581615133818880 : Int) = (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 38629155125494770500163531577458183414740635289776404745476338492684132215771620542007769824173736890802555123189962370362843339321520557230690690690908791852561 * (5074885343237945719521280 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))) = N3.frac (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009) (38606655591033854970395369769570140027083919642352817809611118367240099765993473444666257680789137887517663669947387341017009742506023289573375815581615133818880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38606655591033854970395369769570140027083919642352817809611118367240099765993473444666257680789137887517663669947387341017009742506023289573375815581615133818880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * (19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 : Int) = (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 1 * 38606655591033854970395369769570140027083919642352817809611118367240099765993473444666257680789137887517663669947387341017009742506023289573375815581615133818880 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2)))) = N3.frac (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009) (19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS002G015082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G015082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G015082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G015082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((576947666473 : Int) * 1099511627776 - (1153895332945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1153895332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1153895332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1153895332945 : Int) = (1 : Int) * 1099511627776 * (1153895332945 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) / q11EdgeS002G015082F00LogDown) = N3.frac (1) (1153895332945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((20199570375679839322501434609568536545107483429191717892919365912968473695576656238695703951352546972581758056755641678191873149116917928 : Int) * 19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 - (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655) * (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) = (2050210072784820430828310347439179533201099489398016023716938537672619211931581779113094705735066172707330367480069718191447783366995532744287639283539069391937 : Int) * 418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 * 19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) = N3.frac (2050210072784820430828310347439179533201099489398016023716938537672619211931581779113094705735066172707330367480069718191447783366995532744287639283539069391937) (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G015082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2050210072784820430828310347439179533201099489398016023716938537672619211931581779113094705735066172707330367480069718191447783366995532744287639283539069391937 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768) * (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Int) = (43086300771827176477601809005189472232914778698432384041979688547600363279694132796835344749036448673689877176878526596828380992887691348098017968697326556272829538177506758709 : Int) * 42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogK : Rat) * L2.lo)) = N3.frac (43086300771827176477601809005189472232914778698432384041979688547600363279694132796835344749036448673689877176878526596828380992887691348098017968697326556272829538177506758709) (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((20199570375679839322501434609568536545107483429191717892919365912968473695576656238695703951352546972581758056755641678191873149116917928 : Int) * 19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 + (36399406831316185321906082598171719027214950307195294696275542581730751721776375313915343863919796078269576582438511994163874785787852181009 : Int) * 418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655) * (212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840 : Int) = (10251050363924102154942338687484853743087431264149857937183421595121392542975970832363550066554411120442789402406584104679169601648624927593043441705028094941883 : Int) * 418406705549742296663978752832478783223845789539534689556941565841198669191752157946688316752124837851836710307751472440656766204580995655 * 19303327795516927485197684884785070013541959821176408904805559183620049882996736722333128840394568943758831834973693670508504871253011644786687907790807566909440 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) = N3.frac (10251050363924102154942338687484853743087431264149857937183421595121392542975970832363550066554411120442789402406584104679169601648624927593043441705028094941883) (212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1153895332945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((10251050363924102154942338687484853743087431264149857937183421595121392542975970832363550066554411120442789402406584104679169601648624927593043441705028094941883 : Int) * 1153895332945 + (1 : Int) * 212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840) * (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) = (2050210072821623874019778992340356986460007622236646349439517735025908240539047816671592281907484138087009902079175464172780222679619971484377257617858725653439 : Int) * 212336605750686202337174533732635770148961558032940497952861151019820548712964103945664417244340258381347150184710630375593553583783128092653566985698883236003840 * 1153895332945 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) / q11EdgeS002G015082F00LogDown)) = N3.frac (2050210072821623874019778992340356986460007622236646349439517735025908240539047816671592281907484138087009902079175464172780222679619971484377257617858725653439) (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G015082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2050210072821623874019778992340356986460007622236646349439517735025908240539047816671592281907484138087009902079175464172780222679619971484377257617858725653439 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768) * (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Int) = (43086300771844725726926069053269720672065213599230328963383552517485737981851717334422696502938977640472961180777962546635615151128701449876737751757681520108113838119246475211 : Int) * 42467321150137240467434906746527154029792311606588099590572230203964109742592820789132883448868051676269430036942126075118710716756625618530713397139776647200768 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) / q11EdgeS002G015082F00LogDown)) + ((q11EdgeS002G015082F00LogK : Rat) * L2.hi)) = N3.frac (43086300771844725726926069053269720672065213599230328963383552517485737981851717334422696502938977640472961180777962546635615151128701449876737751757681520108113838119246475211) (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2339451671000 : Int) * 20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 ≤ (43086300771827176477601809005189472232914778698432384041979688547600363279694132796835344749036448673689877176878526596828380992887691348098017968697326556272829538177506758709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6709973912411838043897330981388956939235375307483630816234389530532382027366054886105547216560023001721713595352148041741234636482627128432904247798405082924792697374254301184 rfl
  have hInt114 : (43086300771827176477601809005189472232914778698432384041979688547600363279694132796835344749036448673689877176878526596828380992887691348098017968697326556272829538177506758709 : Int) * 1099511627776 < ((2339451671000 : Int)+1) * 20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13540022821319069619178548471567792991047366051553815964243244042982608656472227121652060934336074027139060462485398342649935253328233323518462842970302501075207302625745698815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogK : Rat) * L2.lo))) = N3.frac (2339451671000) 1099511627776 := root129_rdn_cert (2339451671000 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2339451671002 : Int)-1) * 20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 < (43086300771844725726926069053269720672065213599230328963383552517485737981851717334422696502938977640472961180777962546635615151128701449876737751757681520108113838119246475211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5755580869444963892259436733210171323622135756801040660502538861994345530525155600806123776324053401677292118319264405312246671851388306546014295924750071603650353797043060735 rfl
  have hInt118 : (43086300771844725726926069053269720672065213599230328963383552517485737981851717334422696502938977640472961180777962546635615151128701449876737751757681520108113838119246475211 : Int) * 1099511627776 ≤ (2339451671002 : Int) * 20249996733730907663075879452956749930282741359037446780477633573514990683838282007757608150896097028860774057837546384391169889810860451951367090768707584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14494415864285943770816442719746578606660605602236406119975094711520645153313126406951484374572043627183481939518281979078923217959472145405352794843957512396349646202956939264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) / q11EdgeS002G015082F00LogDown)) + ((q11EdgeS002G015082F00LogK : Rat) * L2.hi))) = N3.frac (2339451671002) 1099511627776 := root129_rup_cert (2339451671002 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G015082F00LogPositive.lo = N3.frac (292431458875) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G015082F00LogPositive.hi = N3.frac (1169725835501) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2339451671000 : Int) * 137438953472 = (292431458875 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) - ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogK : Rat) * L2.lo))) = q11EdgeS002G015082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2339451671002 : Int) * 549755813888 = (1169725835501 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogH0)) + ((2 : Rat) * ((q11EdgeS002G015082F00LogY * q11EdgeS002G015082F00LogP6) / ((1 : Rat) - (q11EdgeS002G015082F00LogY ^ 2))))) + ((q11EdgeS002G015082F00LogUp - q11EdgeS002G015082F00LogDown) / q11EdgeS002G015082F00LogDown)) + ((q11EdgeS002G015082F00LogK : Rat) * L2.hi))) = q11EdgeS002G015082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G015082F00LogValue : QI := ⟨((292431458875 : Rat) / 137438953472), ((1169725835501 : Rat) / 549755813888)⟩
theorem q11EdgeS002G015082F00LogValue_exact : logI q11EdgeS002G015082F00LogArgument = q11EdgeS002G015082F00LogValue := by
  refine q11LogI082_exact q11EdgeS002G015082F00LogArgument q11EdgeS002G015082F00LogK q11EdgeS002G015082F00LogPositive q11EdgeS002G015082F00LogValue q11EdgeS002G015082F00LogK_exact q11EdgeS002G015082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00LogArgument = N3.frac (212158736263603043593333322271729126841316041) (25269947671577546949142941369822426025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25269947671577546949142941369822426025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25269947671577546949142941369822426024999999 rfl
  have hInt7 : (0 : Int) * 25269947671577546949142941369822426025000000 < (212158736263603043593333322271729126841316041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212158736263603043593333322271729126841316040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G015082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F00LogPositive.lo = N3.frac (292431458875) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G015082F00LogPositive.hi = N3.frac (1169725835501) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G015082F00LogValue.lo = N3.frac (292431458875) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G015082F00LogValue.hi = N3.frac (1169725835501) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (292431458875 : Int) * 137438953472 = (292431458875 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G015082F00LogPositive.lo = q11EdgeS002G015082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1169725835501 : Int) * 549755813888 = (1169725835501 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G015082F00LogPositive.hi = q11EdgeS002G015082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G015082F00AtanMagnitude : Rat := ((14541417415715658654429 : Rat) / 840187958450000000000)
def q11EdgeS002G015082F00AtanReduced : Rat := ((840187958450000000000 : Rat) / 14541417415715658654429)
def q11EdgeS002G015082F00AtanRatio : Rat := ((840187958450000000000 : Rat) / 14541417415715658654429)
def q11EdgeS002G015082F00AtanDown : Rat := ((63528637093 : Rat) / 1099511627776)
def q11EdgeS002G015082F00AtanUp : Rat := ((31764318547 : Rat) / 549755813888)
def q11EdgeS002G015082F00AtanIndex : Nat := 0
theorem q11EdgeS002G015082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G015082F00AtanArgument = q11EdgeS002G015082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS002G015082F00AtanArgument = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (0 : Int) * 840187958450000000000 ≤ (14541417415715658654429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14541417415715658654429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G015082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G015082F00AtanMagnitude = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14541417415715658654429 : Int) * 840187958450000000000 = (14541417415715658654429 : Int) * 840187958450000000000 := rfl
  have hBridge11 : q11EdgeS002G015082F00AtanArgument = q11EdgeS002G015082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G015082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS002G015082F00AtanMagnitude = q11EdgeS002G015082F00AtanReduced := by
  have hBridge1 : q11EdgeS002G015082F00AtanMagnitude = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt5 : (1 : Int) * 840187958450000000000 < (14541417415715658654429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13701229457265658654428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (840187958450000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 840187958450000000000 * (14541417415715658654429 : Int) = (840187958450000000000 : Int) * 1 * (14541417415715658654429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G015082F00AtanMagnitude) = N3.frac (840187958450000000000) (14541417415715658654429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G015082F00AtanReduced = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hInt14 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (840187958450000000000 : Int) * 14541417415715658654429 = (840187958450000000000 : Int) * 14541417415715658654429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G015082F00AtanMagnitude) = q11EdgeS002G015082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G015082F00AtanIndex_exact : atIdx q11EdgeS002G015082F00AtanReduced = q11EdgeS002G015082F00AtanIndex := by
  have hBridge1 : q11EdgeS002G015082F00AtanReduced = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (14541417415715658654429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14541417415715658654428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (840187958450000000000 : Int) * 8 < (1 : Int) * 14541417415715658654429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7819913748115658654428 rfl
  have hBridge13 : q11EdgeS002G015082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G015082F00AtanIndex]
theorem q11EdgeS002G015082F00AtanRatio_exact : (q11EdgeS002G015082F00AtanReduced - (q11EdgeS002G015082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS002G015082F00AtanReduced * ((q11EdgeS002G015082F00AtanIndex : Rat) / 4)) = q11EdgeS002G015082F00AtanRatio := by
  have hBridge1 : q11EdgeS002G015082F00AtanReduced = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G015082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G015082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G015082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((840187958450000000000 : Int) * 1 - (0 : Int) * 14541417415715658654429) * (14541417415715658654429 : Int) = (840187958450000000000 : Int) * 14541417415715658654429 * 1 := rfl
  have hBridge16 : (q11EdgeS002G015082F00AtanReduced - ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (840187958450000000000) (14541417415715658654429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840187958450000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14541417415715658654429 * 1 := rfl
  have hBridge22 : (q11EdgeS002G015082F00AtanReduced * ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G015082F00AtanReduced * ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (840187958450000000000 : Int) * 1 * (14541417415715658654429 : Int) = (840187958450000000000 : Int) * 14541417415715658654429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F00AtanReduced - ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F00AtanReduced * ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (840187958450000000000) (14541417415715658654429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G015082F00AtanRatio = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hInt35 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (14541417415715658654429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (840187958450000000000 : Int) * 14541417415715658654429 = (840187958450000000000 : Int) * 14541417415715658654429 := rfl
  have hBridge38 : ((q11EdgeS002G015082F00AtanReduced - ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G015082F00AtanReduced * ((q11EdgeS002G015082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G015082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G015082F00AtanDown_exact : rdn q11EdgeS002G015082F00AtanRatio = q11EdgeS002G015082F00AtanDown := by
  have hBridge1 : q11EdgeS002G015082F00AtanRatio = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hInt2 : 0 < (14541417415715658654429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63528637093 : Int) * 14541417415715658654429 ≤ (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12323760372515361865103 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 < ((63528637093 : Int)+1) * 14541417415715658654429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2217657043200296789325 rfl
  have hBridge5 : (rdn q11EdgeS002G015082F00AtanRatio) = N3.frac (63528637093) 1099511627776 := root129_rdn_cert (63528637093 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63528637093 : Int) * 1099511627776 = (63528637093 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G015082F00AtanRatio) = q11EdgeS002G015082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G015082F00AtanUp_exact : rup q11EdgeS002G015082F00AtanRatio = q11EdgeS002G015082F00AtanUp := by
  have hBridge1 : q11EdgeS002G015082F00AtanRatio = N3.frac (840187958450000000000) (14541417415715658654429) := rfl
  have hInt2 : 0 < (14541417415715658654429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63528637094 : Int)-1) * 14541417415715658654429 < (840187958450000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12323760372515361865102 rfl
  have hInt4 : (840187958450000000000 : Int) * 1099511627776 ≤ (63528637094 : Int) * 14541417415715658654429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217657043200296789326 rfl
  have hBridge5 : (rup q11EdgeS002G015082F00AtanRatio) = N3.frac (63528637094) 1099511627776 := root129_rup_cert (63528637094 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G015082F00AtanUp = N3.frac (31764318547) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63528637094 : Int) * 549755813888 = (31764318547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G015082F00AtanRatio) = q11EdgeS002G015082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G015082F00AtanH0 : Rat := ((8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G015082F00AtanH1 : Rat := ((2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G015082F00AtanH2 : Rat := ((1221512840413315969410664123008231681858190868267959590472225630867646263213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G015082F00AtanH3 : Rat := ((144313998420328630620026257120917300790551195337039 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G015082F00AtanH4 : Rat := ((13261861026182874062352095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G015082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G015082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G015082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G015082F00AtanP1 : Rat := ((4035887730894095490649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G015082F00AtanP2 : Rat := ((16288389776381490941116664419938876046441201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G015082F00AtanP3 : Rat := ((65738112454518878937354862965758730028318483639696168918423829449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G015082F00AtanP4 : Rat := ((265311641507329076465988124860064796599269331664880053360143929695235498216937150322401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G015082F00AtanP5 : Rat := ((1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G015082F00AtanP6 : Rat := ((4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G015082F00AtanH6_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 6 0 = q11EdgeS002G015082F00AtanH6 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G015082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G015082F00AtanH5_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 5 1 = q11EdgeS002G015082F00AtanH5 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4035887730894095490649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH6)) = q11EdgeS002G015082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 5 0 q11EdgeS002G015082F00AtanH6 q11EdgeS002G015082F00AtanH5 q11EdgeS002G015082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0baabf22893af1de : q11EdgeS002G015082F00AtanH4 = N3.frac (13261861026182874062352095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanH4_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 4 2 = q11EdgeS002G015082F00AtanH4 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH4 = N3.frac (13261861026182874062352095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0baabf22893af1de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4035887730894095490649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4035887730894095490649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH5) = N3.frac (-4035887730894095490649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4035887730894095490649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13261861026182874062352095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH5)) = N3.frac (13261861026182874062352095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13261861026182874062352095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13261861026182874062352095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH5)) = q11EdgeS002G015082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 4 1 q11EdgeS002G015082F00AtanH5 q11EdgeS002G015082F00AtanH4 q11EdgeS002G015082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4f42c42c6af9a3ea : q11EdgeS002G015082F00AtanH3 = N3.frac (144313998420328630620026257120917300790551195337039) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanH3_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 3 3 = q11EdgeS002G015082F00AtanH3 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH3 = N3.frac (144313998420328630620026257120917300790551195337039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f42c42c6af9a3ea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH4 = N3.frac (13261861026182874062352095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0baabf22893af1de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4035887730894095490649 : Int) * (13261861026182874062352095 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-53523382204394040305505902570674022198018059655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH4) = N3.frac (-53523382204394040305505902570674022198018059655) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-53523382204394040305505902570674022198018059655 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144313998420328630620026257120917300790551195337039 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH4)) = N3.frac (144313998420328630620026257120917300790551195337039) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144313998420328630620026257120917300790551195337039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144313998420328630620026257120917300790551195337039 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH4)) = q11EdgeS002G015082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 3 2 q11EdgeS002G015082F00AtanH4 q11EdgeS002G015082F00AtanH3 q11EdgeS002G015082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7ef230972f9d7fbf : q11EdgeS002G015082F00AtanH2 = N3.frac (1221512840413315969410664123008231681858190868267959590472225630867646263213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanH2_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 2 4 = q11EdgeS002G015082F00AtanH2 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH2 = N3.frac (1221512840413315969410664123008231681858190868267959590472225630867646263213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef230972f9d7fbf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH3 = N3.frac (144313998420328630620026257120917300790551195337039) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4f42c42c6af9a3ea
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4035887730894095490649 : Int) * (144313998420328630620026257120917300790551195337039 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-582435095620874198112209001322169922051094453368869501209493325627848311 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH3) = N3.frac (-582435095620874198112209001322169922051094453368869501209493325627848311) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-582435095620874198112209001322169922051094453368869501209493325627848311 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221512840413315969410664123008231681858190868267959590472225630867646263213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH3)) = N3.frac (1221512840413315969410664123008231681858190868267959590472225630867646263213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221512840413315969410664123008231681858190868267959590472225630867646263213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221512840413315969410664123008231681858190868267959590472225630867646263213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH3)) = q11EdgeS002G015082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 2 3 q11EdgeS002G015082F00AtanH3 q11EdgeS002G015082F00AtanH2 q11EdgeS002G015082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_af5007ae543444ee : q11EdgeS002G015082F00AtanH1 = N3.frac (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanH1_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 1 5 = q11EdgeS002G015082F00AtanH1 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH1 = N3.frac (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5007ae543444ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH2 = N3.frac (1221512840413315969410664123008231681858190868267959590472225630867646263213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7ef230972f9d7fbf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4035887730894095490649 : Int) * (1221512840413315969410664123008231681858190868267959590472225630867646263213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4929888685753699171940952042823427748242722320697570099726212984259612488719338821777198634195237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH2) = N3.frac (-4929888685753699171940952042823427748242722320697570099726212984259612488719338821777198634195237) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4929888685753699171940952042823427748242722320697570099726212984259612488719338821777198634195237 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH2)) = N3.frac (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH2)) = q11EdgeS002G015082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 1 4 q11EdgeS002G015082F00AtanH2 q11EdgeS002G015082F00AtanH1 q11EdgeS002G015082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4e85e7ce74566c0d : q11EdgeS002G015082F00AtanH0 = N3.frac (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanH0_exact : hsum (-q11EdgeS002G015082F00AtanDown ^ 2) 0 6 = q11EdgeS002G015082F00AtanH0 := by
  have hBridge1 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge8 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (-4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G015082F00AtanH0 = N3.frac (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e85e7ce74566c0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G015082F00AtanH1 = N3.frac (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_af5007ae543444ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4035887730894095490649 : Int) * (2462135137802897445994309118583009264617881001001236379189106844050404170787920496454744011777550043 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9936900994461956884814794641346392868588879462624444606687839362268762390911122807424591626624097720238615630339236047907 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH1) = N3.frac (-9936900994461956884814794641346392868588879462624444606687839362268762390911122807424591626624097720238615630339236047907) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9936900994461956884814794641346392868588879462624444606687839362268762390911122807424591626624097720238615630339236047907 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH1)) = N3.frac (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G015082F00AtanDown ^ 2)) * q11EdgeS002G015082F00AtanH1)) = q11EdgeS002G015082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G015082F00AtanDown ^ 2) 0 5 q11EdgeS002G015082F00AtanH1 q11EdgeS002G015082F00AtanH0 q11EdgeS002G015082F00AtanH1_exact hBridge33
theorem q11EdgeS002G015082F00AtanP0_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G015082F00AtanP0 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G015082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f9cd565103bdbbb7 : q11EdgeS002G015082F00AtanP1 = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP1_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G015082F00AtanP1 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP1 = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9cd565103bdbbb7
  have hBridge2 : q11EdgeS002G015082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP0 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4035887730894095490649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4035887730894095490649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP0 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 0 q11EdgeS002G015082F00AtanP0 q11EdgeS002G015082F00AtanP1 q11EdgeS002G015082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_58b98bf808408715 : q11EdgeS002G015082F00AtanP2 = N3.frac (16288389776381490941116664419938876046441201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP2_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G015082F00AtanP2 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP2 = N3.frac (16288389776381490941116664419938876046441201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58b98bf808408715
  have hBridge2 : q11EdgeS002G015082F00AtanP1 = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f9cd565103bdbbb7
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4035887730894095490649 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16288389776381490941116664419938876046441201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP1 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (16288389776381490941116664419938876046441201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16288389776381490941116664419938876046441201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16288389776381490941116664419938876046441201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP1 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 1 q11EdgeS002G015082F00AtanP1 q11EdgeS002G015082F00AtanP2 q11EdgeS002G015082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_21ac9bff13a05649 : q11EdgeS002G015082F00AtanP3 = N3.frac (65738112454518878937354862965758730028318483639696168918423829449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP3_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G015082F00AtanP3 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP3 = N3.frac (65738112454518878937354862965758730028318483639696168918423829449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21ac9bff13a05649
  have hBridge2 : q11EdgeS002G015082F00AtanP2 = N3.frac (16288389776381490941116664419938876046441201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_58b98bf808408715
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16288389776381490941116664419938876046441201 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (65738112454518878937354862965758730028318483639696168918423829449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP2 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (65738112454518878937354862965758730028318483639696168918423829449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65738112454518878937354862965758730028318483639696168918423829449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (65738112454518878937354862965758730028318483639696168918423829449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP2 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 2 q11EdgeS002G015082F00AtanP2 q11EdgeS002G015082F00AtanP3 q11EdgeS002G015082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f0b812832e7f8b0 : q11EdgeS002G015082F00AtanP4 = N3.frac (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP4_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G015082F00AtanP4 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP4 = N3.frac (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f0b812832e7f8b0
  have hBridge2 : q11EdgeS002G015082F00AtanP3 = N3.frac (65738112454518878937354862965758730028318483639696168918423829449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_21ac9bff13a05649
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65738112454518878937354862965758730028318483639696168918423829449 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP3 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP3 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 3 q11EdgeS002G015082F00AtanP3 q11EdgeS002G015082F00AtanP4 q11EdgeS002G015082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2464862497b328f0 : q11EdgeS002G015082F00AtanP5 = N3.frac (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP5_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G015082F00AtanP5 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP5 = N3.frac (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2464862497b328f0
  have hBridge2 : q11EdgeS002G015082F00AtanP4 = N3.frac (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f0b812832e7f8b0
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (265311641507329076465988124860064796599269331664880053360143929695235498216937150322401 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP4 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP4 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 4 q11EdgeS002G015082F00AtanP4 q11EdgeS002G015082F00AtanP5 q11EdgeS002G015082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f8ed7f27462ad10a : q11EdgeS002G015082F00AtanP6 = N3.frac (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanP6_exact : (q11EdgeS002G015082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G015082F00AtanP6 := by
  have hBridge1 : q11EdgeS002G015082F00AtanP6 = N3.frac (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f8ed7f27462ad10a
  have hBridge2 : q11EdgeS002G015082F00AtanP5 = N3.frac (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2464862497b328f0
  have hBridge3 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63528637093 : Int) * (63528637093 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4035887730894095490649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G015082F00AtanDown ^ 2) = (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanDown) := pow_two q11EdgeS002G015082F00AtanDown
  have hBridge10 : (q11EdgeS002G015082F00AtanDown ^ 2) = N3.frac (4035887730894095490649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1070767998822802067069700220000805171057303931412945979007759400241754774636294066983218126099232990630728249 : Int) * (4035887730894095490649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G015082F00AtanP5 * (q11EdgeS002G015082F00AtanDown ^ 2)) = N3.frac (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G015082F00AtanP5 * (q11EdgeS002G015082F00AtanDown ^ 2)) = q11EdgeS002G015082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G015082F00AtanDown ^ 2) 5 q11EdgeS002G015082F00AtanP5 q11EdgeS002G015082F00AtanP6 q11EdgeS002G015082F00AtanP5_exact hBridge19
def q11EdgeS002G015082F00AtanSeries : QI := ⟨((8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Rat) / (45045 * 2 ^ 520)), ((8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F00AtanShifted : QI := ⟨((8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Rat) / (45045 * 2 ^ 520)), ((8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G015082F00AtanPositive : QI := ⟨((4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G015082F00AtanValue : QI := ⟨((1663650742655 : Rat) / 1099511627776), ((1663650742657 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_aa269a444ffced13 : q11EdgeS002G015082F00AtanSeries.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cd6ca071821381c : q11EdgeS002G015082F00AtanSeries.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanSeries_exact : atser q11EdgeS002G015082F00AtanRatio = q11EdgeS002G015082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G015082F00AtanRatio q11EdgeS002G015082F00AtanDown q11EdgeS002G015082F00AtanUp q11EdgeS002G015082F00AtanH0 q11EdgeS002G015082F00AtanP6 q11EdgeS002G015082F00AtanSeries
    q11EdgeS002G015082F00AtanDown_exact q11EdgeS002G015082F00AtanUp_exact q11EdgeS002G015082F00AtanH0_exact q11EdgeS002G015082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00AtanDown = N3.frac (63528637093) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G015082F00AtanUp = N3.frac (31764318547) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G015082F00AtanH0 = N3.frac (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4e85e7ce74566c0d
  have hBridge7 : q11EdgeS002G015082F00AtanP6 = N3.frac (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f8ed7f27462ad10a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63528637093 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63528637093 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G015082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63528637093 : Int) * (8937558926576676306272945136349089751683841692690635027351546831051075247897443616584296557489053488205165875255230828499933 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (567790937543792301899345650971420725795608264567006183372330547562037943171111706800413212243411290372251738816957268053717965131814769 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) = N3.frac (567790937543792301899345650971420725795608264567006183372330547562037943171111706800413212243411290372251738816957268053717965131814769) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63528637093 : Int) * (4321499429082970145983961241245245203873687206261806772482028317159331423760828142054543915379895271001445174324033363765839643601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) = N3.frac (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat)) = N3.frac (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((567790937543792301899345650971420725795608264567006183372330547562037943171111706800413212243411290372251738816957268053717965131814769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) - ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat))) = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((567790937543792301899345650971420725795608264567006183372330547562037943171111706800413212243411290372251738816957268053717965131814769 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (274538968927818700190768305093647005968690272338403359595500395825364670678612648265724571811800667899797697158167637154704082548760388691893 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8923422619018542771018260189446485241231245196863931517652574431232335084130729229383047721740579691205678750663016157414577051930206095874112428827884837482717 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) + ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat))) = N3.frac (8923422619018542771018260189446485241231245196863931517652574431232335084130729229383047721740579691205678750663016157414577051930206095874112428827884837482717) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31764318547 : Int) * 1099511627776 - (63528637093 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G015082F00AtanUp - q11EdgeS002G015082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8923422619018542771018260189446485241231245196863931517652574431232335084130729229383047721740579691205678750663016157414577051930206095874112428827884837482717 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) + ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F00AtanUp - q11EdgeS002G015082F00AtanDown)) = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G015082F00AtanSeries.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa269a444ffced13
  have hBridge52 : q11EdgeS002G015082F00AtanSeries.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cd6ca071821381c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) - ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat))) = q11EdgeS002G015082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanH0) + ((q11EdgeS002G015082F00AtanDown * q11EdgeS002G015082F00AtanP6) / (13 : Rat))) + (q11EdgeS002G015082F00AtanUp - q11EdgeS002G015082F00AtanDown)) = q11EdgeS002G015082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_438f26e6d8455fc4 : q11EdgeS002G015082F00AtanShifted.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_716fb82b3c8652a9 : q11EdgeS002G015082F00AtanShifted.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanShifted_exact : atanS q11EdgeS002G015082F00AtanReduced = q11EdgeS002G015082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G015082F00AtanReduced q11EdgeS002G015082F00AtanRatio q11EdgeS002G015082F00AtanIndex q11EdgeS002G015082F00AtanSeries q11EdgeS002G015082F00AtanShifted
    q11EdgeS002G015082F00AtanIndex_exact q11EdgeS002G015082F00AtanRatio_exact q11EdgeS002G015082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00AtanSeries.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa269a444ffced13
  have hBridge5 : q11EdgeS002G015082F00AtanSeries.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cd6ca071821381c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G015082F00AtanSeries.lo) = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G015082F00AtanSeries.hi) = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G015082F00AtanShifted.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_438f26e6d8455fc4
  have hBridge17 : q11EdgeS002G015082F00AtanShifted.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716fb82b3c8652a9
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G015082F00AtanSeries.lo) = q11EdgeS002G015082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G015082F00AtanSeries.hi) = q11EdgeS002G015082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G015082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28af5d0664dd47fe : q11EdgeS002G015082F00AtanPositive.lo = N3.frac (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adfd4d5ef821d8b7 : q11EdgeS002G015082F00AtanPositive.hi = N3.frac (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G015082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G015082F00AtanPositive_exact : atanP q11EdgeS002G015082F00AtanMagnitude = q11EdgeS002G015082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G015082F00AtanMagnitude q11EdgeS002G015082F00AtanReduced q11EdgeS002G015082F00AtanShifted q11EdgeS002G015082F00AtanPositive
    q11EdgeS002G015082F00AtanReduced_exact q11EdgeS002G015082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00AtanMagnitude = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (1 : Int) * 840187958450000000000 < (14541417415715658654429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13701229457265658654428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G015082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G015082F00AtanShifted.lo = N3.frac (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_438f26e6d8455fc4
  have hBridge24 : q11EdgeS002G015082F00AtanShifted.hi = N3.frac (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_716fb82b3c8652a9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8923422619159161934467244059509069288447278373106377120988918056722785809377054099358184064098898879618173746503910561526940813258531549938585969639506678460637 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F00AtanShifted.hi) = N3.frac (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8923422619018540868463205519662892919206890897890180154628987126097053087312986159605879918954927209734396094884387611816535745828480613774820365918391202664227 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F00AtanShifted.lo) = N3.frac (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G015082F00AtanPositive.lo = N3.frac (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28af5d0664dd47fe
  have hBridge46 : q11EdgeS002G015082F00AtanPositive.hi = N3.frac (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adfd4d5ef821d8b7
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G015082F00AtanShifted.hi) = q11EdgeS002G015082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G015082F00AtanShifted.lo) = q11EdgeS002G015082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G015082F00AtanValue_exact : atanI q11EdgeS002G015082F00AtanArgument = q11EdgeS002G015082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G015082F00AtanArgument q11EdgeS002G015082F00AtanMagnitude q11EdgeS002G015082F00AtanPositive q11EdgeS002G015082F00AtanValue
    q11EdgeS002G015082F00AtanMagnitude_exact q11EdgeS002G015082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00AtanArgument = N3.frac (14541417415715658654429) (840187958450000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (840187958450000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 840187958449999999999 rfl
  have hInt7 : (0 : Int) * 840187958450000000000 ≤ (14541417415715658654429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14541417415715658654429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G015082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G015082F00AtanPositive.lo = N3.frac (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28af5d0664dd47fe
  have hBridge10 : q11EdgeS002G015082F00AtanPositive.hi = N3.frac (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_adfd4d5ef821d8b7
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1663650742655 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 753542768511208244015422115350277803702334063848963414973973743635493073997894371413885775913178156313973103541686750706704191487303336340861507364484429760112748749737951232 rfl
  have hInt13 : (4462073816365485732154199818798385834413244076727074834874124037799985432458624326734524380456059873869071248025347471269913945866403748832653169220408911862208393705950686807 : Int) * 1099511627776 < ((1663650742655 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2195454830142425966679460482521706272529638755431233653871523449882313863183076935080452250263228898863260710188832117265499634934884814260882163140784408639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G015082F00AtanPositive.lo) = N3.frac (1663650742655) 1099511627776 := root129_rdn_cert (1663650742655 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1663650742657 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 753582684194874102491286653626521038013544475148225591877429624580610998155182396597026193619506814072578312947376956004118071508242127046144718192454919865878453218101428223 rfl
  have hInt17 : (4462073816368167866148819199107445638485982472016548375371707145049495638728451253081300124453335039656833497002121896791436197916739138433206128731111685268194292539434062249 : Int) * 1099511627776 ≤ (1663650742657 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2195414914458760108203595944245463038218428344131971476968067568937195939025788909897311832556900241104655500783141911968085754913946023555598952312813918534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G015082F00AtanPositive.hi) = N3.frac (1663650742657) 1099511627776 := root129_rup_cert (1663650742657 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G015082F00AtanValue.lo = N3.frac (1663650742655) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G015082F00AtanValue.hi = N3.frac (1663650742657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663650742655 : Int) * 1099511627776 = (1663650742655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G015082F00AtanPositive.lo) = q11EdgeS002G015082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663650742657 : Int) * 1099511627776 = (1663650742657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G015082F00AtanPositive.hi) = q11EdgeS002G015082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G015082F00 : EV := ⟨⟨((240583928531 : Rat) / 549755813888), ((240583928533 : Rat) / 549755813888)⟩, ⟨((292431458875 : Rat) / 274877906944), ((1169725835501 : Rat) / 1099511627776)⟩, ⟨((1663650742655 : Rat) / 1099511627776), ((1663650742657 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G015082F00AtU_exact : edge q11EdgeS002G015082F00U q11EdgeS002G015082Y = q11EdgeS002G015082F00 := by
  refine q11Edge082_exact q11EdgeS002G015082F00U q11EdgeS002G015082Y q11EdgeS002G015082F00LogArgument q11EdgeS002G015082F00AtanArgument q11EdgeS002G015082F00LogValue q11EdgeS002G015082F00AtanValue q11EdgeS002G015082F00
    q11EdgeS002G015082F00LogArgument_exact q11EdgeS002G015082F00AtanArgument_exact q11EdgeS002G015082F00LogValue_exact q11EdgeS002G015082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G015082F00U = N3.frac (14541417415715658654429) (5026922286208286605000) := rfl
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
  have hInt18 : (0 : Int) * 5026922286208286605000 ≤ (14541417415715658654429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14541417415715658654429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G015082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1005384457241657321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1005384457241657320 rfl
  have hInt22 : (0 : Int) * 1005384457241657321 ≤ (168037591690000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168037591690000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G015082F00LogValue.lo = N3.frac (292431458875) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G015082F00LogValue.hi = N3.frac (1169725835501) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (292431458875 : Int) * (274877906944 : Int) = (292431458875 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) = N3.frac (292431458875) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1169725835501 : Int) * (1099511627776 : Int) = (1169725835501 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) = N3.frac (1169725835501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G015082F00AtanValue.lo = N3.frac (1663650742655) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G015082F00AtanValue.hi = N3.frac (1663650742657) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((292431458875 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (17553551931 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) - (1 : Rat)) = N3.frac (17553551931) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14541417415715658654429 : Int) * (17553551931 : Int) * (1381789876403081140010871685120000 : Int) = (255253525757112629720389034652399 : Int) * 5026922286208286605000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) - (1 : Rat))) = N3.frac (255253525757112629720389034652399) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (168037591690000000 : Int) * (1663650742655 : Int) * (8636186727519257125067948032 : Int) = (2184030189133016847944921875 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.lo) = N3.frac (2184030189133016847944921875) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381789876403081140010871685120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((255253525757112629720389034652399 : Int) * 8636186727519257125067948032 + (2184030189133016847944921875 : Int) * 1381789876403081140010871685120000) * (1381789876403081140010871685120000 : Int) = (604698356018395325391576534652399 : Int) * 1381789876403081140010871685120000 * 8636186727519257125067948032 := rfl
  have hBridge57 : ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.lo)) = N3.frac (604698356018395325391576534652399) (1381789876403081140010871685120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1169725835501 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (70214207725 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) - (1 : Rat)) = N3.frac (70214207725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5026922286208286605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (221086380224492982401739469619200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14541417415715658654429 : Int) * (70214207725 : Int) * (221086380224492982401739469619200 : Int) = (40840564121719677451890871890561 : Int) * 5026922286208286605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) - (1 : Rat))) = N3.frac (40840564121719677451890871890561) (221086380224492982401739469619200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1005384457241657321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (168037591690000000 : Int) * (1663650742657 : Int) * (8636186727519257125067948032 : Int) = (2184030189135642435315078125 : Int) * 1005384457241657321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.hi) = N3.frac (2184030189135642435315078125) (8636186727519257125067948032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (221086380224492982401739469619200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8636186727519257125067948032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7623668283603206289715154124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((40840564121719677451890871890561 : Int) * 8636186727519257125067948032 + (2184030189135642435315078125 : Int) * 221086380224492982401739469619200) * (7623668283603206289715154124800 : Int) = (3336266791848004268826099030709 : Int) * 221086380224492982401739469619200 * 8636186727519257125067948032 := rfl
  have hBridge77 : ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.hi)) = N3.frac (3336266791848004268826099030709) (7623668283603206289715154124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381789876403081140010871685120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (481167857062 : Int) * 1381789876403081140010871685120000 ≤ (604698356018395325391576534652399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 420617747622384102701262515994624 rfl
  have hInt80 : (604698356018395325391576534652399 : Int) * 1099511627776 < ((481167857062 : Int)+1) * 1381789876403081140010871685120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 961172128780697037309609169125375 rfl
  have hBridge81 : (rdn ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.lo))) = N3.frac (481167857062) 1099511627776 := root129_rdn_cert (481167857062 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7623668283603206289715154124800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((481167857066 : Int)-1) * 7623668283603206289715154124800 < (3336266791848004268826099030709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4051093608610578440816829661183 rfl
  have hInt84 : (3336266791848004268826099030709 : Int) * 1099511627776 ≤ (481167857066 : Int) * 7623668283603206289715154124800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3572574674992627848898324463616 rfl
  have hBridge85 : (rup ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.hi))) = N3.frac (481167857066) 1099511627776 := root129_rup_cert (481167857066 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G015082F00.g.lo = N3.frac (240583928531) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (481167857062 : Int) * 549755813888 = (240583928531 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.lo))) = q11EdgeS002G015082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G015082F00.g.hi = N3.frac (240583928533) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (481167857066 : Int) * 549755813888 = (240583928533 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G015082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS002G015082Y * q11EdgeS002G015082F00AtanValue.hi))) = q11EdgeS002G015082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G015082F00.l.lo = N3.frac (292431458875) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (292431458875 : Int) * 274877906944 = (292431458875 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.lo) = q11EdgeS002G015082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G015082F00.l.hi = N3.frac (1169725835501) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1169725835501 : Int) * 1099511627776 = (1169725835501 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G015082F00LogValue.hi) = q11EdgeS002G015082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G015082F00.a.lo = N3.frac (1663650742655) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663650742655 : Int) * 1099511627776 = (1663650742655 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G015082F00AtanValue.lo = q11EdgeS002G015082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G015082F00.a.hi = N3.frac (1663650742657) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663650742657 : Int) * 1099511627776 = (1663650742657 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G015082F00AtanValue.hi = q11EdgeS002G015082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G015082F00_exact : edge (q11EdgeS002G015082X + frequencyEdge 0) q11EdgeS002G015082Y = q11EdgeS002G015082F00 := by
  rw [q11EdgeS002G015082F00U_exact]
  exact q11EdgeS002G015082F00AtU_exact

end Li2Lean.P0.Q11Data
end
