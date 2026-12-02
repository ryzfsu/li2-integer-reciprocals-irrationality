/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G005.Coordinates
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
def q11EdgeS002G005082E2U : Rat := ((79425327261298241089 : Rat) / 200862558245140805000)
def q11EdgeS002G005082E2LogArgument : Rat := ((7213050949232904654414093002205167905921 : Rat) / 40345767304782582385052394276048025000000)
def q11EdgeS002G005082E2AtanArgument : Rat := ((79425327261298241089 : Rat) / 30077705010000000000)
theorem q11EdgeS002G005082E2U_exact : q11EdgeS002G005082X - 2 = q11EdgeS002G005082E2U := by
  have hBridge1 : q11EdgeS002G005082X = N3.frac (481150443751579851089) (200862558245140805000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481150443751579851089 : Int) * 1 - (2 : Int) * 200862558245140805000) * (200862558245140805000 : Int) = (79425327261298241089 : Int) * 200862558245140805000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082X - (2 : Rat)) = N3.frac (79425327261298241089) (200862558245140805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G005082E2U = N3.frac (79425327261298241089) (200862558245140805000) := rfl
  have hInt9 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79425327261298241089 : Int) * 200862558245140805000 = (79425327261298241089 : Int) * 200862558245140805000 := rfl
  have hBridge12 : (q11EdgeS002G005082X - (2 : Rat)) = q11EdgeS002G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G005082E2LogArgument_exact : q11EdgeS002G005082E2U ^ 2 + q11EdgeS002G005082Y ^ 2 = q11EdgeS002G005082E2LogArgument := by
  have hBridge1 : q11EdgeS002G005082E2U = N3.frac (79425327261298241089) (200862558245140805000) := rfl
  have hInt2 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79425327261298241089 : Int) * (79425327261298241089 : Int) * (40345767304782582385052394276048025000000 : Int) = (6308382610564325554314093002205167905921 : Int) * 200862558245140805000 * 200862558245140805000 := rfl
  have hBridge6 : (q11EdgeS002G005082E2U * q11EdgeS002G005082E2U) = N3.frac (6308382610564325554314093002205167905921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2U ^ 2) = (q11EdgeS002G005082E2U * q11EdgeS002G005082E2U) := pow_two q11EdgeS002G005082E2U
  have hBridge8 : (q11EdgeS002G005082E2U ^ 2) = N3.frac (6308382610564325554314093002205167905921) (40345767304782582385052394276048025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt10 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6015541002000000 : Int) * (6015541002000000 : Int) * (1613830692191303295402095771041921 : Int) = (36186733546743164004000000000000 : Int) * 40172511649028161 * 40172511649028161 := rfl
  have hBridge14 : (q11EdgeS002G005082Y * q11EdgeS002G005082Y) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G005082Y ^ 2) = (q11EdgeS002G005082Y * q11EdgeS002G005082Y) := pow_two q11EdgeS002G005082Y
  have hBridge16 : (q11EdgeS002G005082Y ^ 2) = N3.frac (36186733546743164004000000000000) (1613830692191303295402095771041921) := hBridge15.trans hBridge14
  have hInt17 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1613830692191303295402095771041921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6308382610564325554314093002205167905921 : Int) * 1613830692191303295402095771041921 + (36186733546743164004000000000000 : Int) * 40345767304782582385052394276048025000000) * (40345767304782582385052394276048025000000 : Int) = (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 * 1613830692191303295402095771041921 := rfl
  have hBridge21 : ((q11EdgeS002G005082E2U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G005082E2LogArgument = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := rfl
  have hInt23 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 = (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 := rfl
  have hBridge26 : ((q11EdgeS002G005082E2U ^ 2) + (q11EdgeS002G005082Y ^ 2)) = q11EdgeS002G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G005082E2AtanArgument_exact : q11EdgeS002G005082E2U / q11EdgeS002G005082Y = q11EdgeS002G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G005082E2U = N3.frac (79425327261298241089) (200862558245140805000) := rfl
  have hBridge2 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
  have hInt3 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6015541002000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79425327261298241089 : Int) * 40172511649028161 * (30077705010000000000 : Int) = (79425327261298241089 : Int) * 200862558245140805000 * (6015541002000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G005082E2U / q11EdgeS002G005082Y) = N3.frac (79425327261298241089) (30077705010000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G005082E2AtanArgument = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hInt10 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79425327261298241089 : Int) * 30077705010000000000 = (79425327261298241089 : Int) * 30077705010000000000 := rfl
  have hBridge13 : (q11EdgeS002G005082E2U / q11EdgeS002G005082Y) = q11EdgeS002G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G005082E2LogK : Int := -2
def q11EdgeS002G005082E2LogDown : Rat := ((786286534645 : Rat) / 1099511627776)
def q11EdgeS002G005082E2LogUp : Rat := ((393143267323 : Rat) / 549755813888)
def q11EdgeS002G005082E2LogY : Rat := ((-313225093131 : Rat) / 1885798162421)
theorem q11EdgeS002G005082E2LogK_exact : logRed q11EdgeS002G005082E2LogArgument = q11EdgeS002G005082E2LogK := by
  have hBridge1 : q11EdgeS002G005082E2LogArgument = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := rfl
  have hInt2 : (40345767304782582385052394276048025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (17097711256289803731738440331458817212481 : Int) * 7213050949232904654414093002205167905921 + (-3056743511041669044825099357109653041171 : Int) * 40345767304782582385052394276048025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G005082E2LogArgument.num = (7213050949232904654414093002205167905921 : Int) ∧ q11EdgeS002G005082E2LogArgument.den = (40345767304782582385052394276048025000000 : Nat) := N3.canonical hInt2 (17097711256289803731738440331458817212481) (-3056743511041669044825099357109653041171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 7213050949232904654414093002205167905921 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7213050949232904654414093002205167905921 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7213050949232904654414093002205167905921 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40345767304782582385052394276048025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40345767304782582385052394276048025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40345767304782582385052394276048025000000 = 134 := N3.log2 hInt8 hInt9
  have hInt11 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt12 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge13 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge13]
  have hBridge16 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge15
  have hBridge17 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge16.trans hBridge14
  have hInt18 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7213050949232904654414093002205167905921 : Int) * 4 * (10086441826195645596263098569012006250000 : Int) = (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G005082E2LogArgument / pow2z (-2 : Int)) = N3.frac (7213050949232904654414093002205167905921) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (7213050949232904654414093002205167905921 : Int) * 3 ≤ (4 : Int) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18706614457083868421810115269432521282237 rfl
  have hBridge43 : (q11EdgeS002G005082E2LogArgument / pow2z (-2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (10086441826195645596263098569012006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10086441826195645596263098569012006249999 rfl
  have hInt46 : (2 : Int) * 10086441826195645596263098569012006250000 ≤ (7213050949232904654414093002205167905921 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1466269195307422770716081868591491217763 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G005082E2LogArgument / pow2z (-2 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (132 : Int) - 134 = -2 := rfl
  have he : (Nat.log2 q11EdgeS002G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G005082E2LogArgument.den : Int) = -2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7213050949232904654414093002205167905921 : Int) - (Nat.log2 40345767304782582385052394276048025000000 : Int)) = -2
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS002G005082E2LogArgument (-2) he hBridge43 hBridge47
theorem q11EdgeS002G005082E2LogDown_exact : rdn (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK) = q11EdgeS002G005082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G005082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G005082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G005082E2LogArgument = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := rfl
  have hInt11 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7213050949232904654414093002205167905921 : Int) * 4 * (10086441826195645596263098569012006250000 : Int) = (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK) = N3.frac (7213050949232904654414093002205167905921) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (10086441826195645596263098569012006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (786286534645 : Int) * 10086441826195645596263098569012006250000 ≤ (7213050949232904654414093002205167905921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4533375441179604890746146047010407211696 rfl
  have hInt19 : (7213050949232904654414093002205167905921 : Int) * 1099511627776 < ((786286534645 : Int)+1) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5553066385016040705516952522001599038303 rfl
  have hBridge20 : (rdn (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK)) = N3.frac (786286534645) 1099511627776 := root129_rdn_cert (786286534645 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G005082E2LogDown = N3.frac (786286534645) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (786286534645 : Int) * 1099511627776 = (786286534645 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK)) = q11EdgeS002G005082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G005082E2LogUp_exact : rup (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK) = q11EdgeS002G005082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G005082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G005082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G005082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G005082E2LogArgument = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := rfl
  have hInt18 : (40345767304782582385052394276048025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10086441826195645596263098569012006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7213050949232904654414093002205167905921 : Int) * 4 * (10086441826195645596263098569012006250000 : Int) = (7213050949232904654414093002205167905921 : Int) * 40345767304782582385052394276048025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK) = N3.frac (7213050949232904654414093002205167905921) (10086441826195645596263098569012006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (10086441826195645596263098569012006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((786286534646 : Int)-1) * 10086441826195645596263098569012006250000 < (7213050949232904654414093002205167905921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4533375441179604890746146047010407211695 rfl
  have hInt26 : (7213050949232904654414093002205167905921 : Int) * 1099511627776 ≤ (786286534646 : Int) * 10086441826195645596263098569012006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5553066385016040705516952522001599038304 rfl
  have hBridge27 : (rup (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK)) = N3.frac (786286534646) 1099511627776 := root129_rup_cert (786286534646 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G005082E2LogUp = N3.frac (393143267323) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (786286534646 : Int) * 549755813888 = (393143267323 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G005082E2LogArgument / pow2z q11EdgeS002G005082E2LogK)) = q11EdgeS002G005082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G005082E2LogY_exact : logCoordinate q11EdgeS002G005082E2LogDown = q11EdgeS002G005082E2LogY := by
  have hBridge1 : q11EdgeS002G005082E2LogDown = N3.frac (786286534645) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((786286534645 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-313225093131 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G005082E2LogDown - (1 : Rat)) = N3.frac (-313225093131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((786286534645 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1885798162421 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G005082E2LogDown + (1 : Rat)) = N3.frac (1885798162421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-313225093131 : Int) * 1099511627776 * (1885798162421 : Int) = (-313225093131 : Int) * 1099511627776 * (1885798162421 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G005082E2LogDown - (1 : Rat)) / (q11EdgeS002G005082E2LogDown + (1 : Rat))) = N3.frac (-313225093131) (1885798162421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G005082E2LogDown = ((q11EdgeS002G005082E2LogDown - (1 : Rat)) / (q11EdgeS002G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G005082E2LogDown = N3.frac (-313225093131) (1885798162421) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt23 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-313225093131 : Int) * 1885798162421 = (-313225093131 : Int) * 1885798162421 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G005082E2LogDown = q11EdgeS002G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G005082E2LogH0 : Rat := ((221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692 : Rat) / 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385)
def q11EdgeS002G005082E2LogH1 : Rat := ((62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161 : Rat) / 184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955)
def q11EdgeS002G005082E2LogH2 : Rat := ((3532815750042519483602097694303937276164474452084600146266367114961609003872 : Rat) / 17315378080070859702881630065712979999759474087507132377216779051850369500585)
def q11EdgeS002G005082E2LogH3 : Rat := ((142167288138117429752522637571834050022077251117191 : Rat) / 973804008737033866757980582118714808081183508706237)
def q11EdgeS002G005082E2LogH4 : Rat := ((40001571433996935872842100 : Rat) / 352067236229651609361542859)
def q11EdgeS002G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082E2LogP1 : Rat := ((98109958966923623383161 : Rat) / 3556234709390420296581241)
def q11EdgeS002G005082E2LogP2 : Rat := ((9625564048491437093600780690896973771418351921 : Rat) / 12646805308273167100752994572970322182872513100081)
def q11EdgeS002G005082E2LogP3 : Rat := ((944363693830990123486843447756197588532669836499111373372756923402281 : Rat) / 44975008000184051176315922248605142856518114513005538642121504030780180521)
def q11EdgeS002G005082E2LogP4 : Rat := ((92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241 : Rat) / 159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561)
def q11EdgeS002G005082E2LogP5 : Rat := ((9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801 : Rat) / 568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201)
def q11EdgeS002G005082E2LogP6 : Rat := ((891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961 : Rat) / 2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441)
theorem q11EdgeS002G005082E2LogH6_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 6 0 = q11EdgeS002G005082E2LogH6 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G005082E2LogH5_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 5 1 = q11EdgeS002G005082E2LogH5 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3556234709390420296581241 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH6)) = q11EdgeS002G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 5 0 q11EdgeS002G005082E2LogH6 q11EdgeS002G005082E2LogH5 q11EdgeS002G005082E2LogH6_exact hBridge32
theorem q11EdgeS002G005082E2LogH4_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 4 2 = q11EdgeS002G005082E2LogH4 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH4 = N3.frac (40001571433996935872842100) (352067236229651609361542859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39118581803294623262393651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (1 : Int) * (39118581803294623262393651 : Int) = (98109958966923623383161 : Int) * 3556234709390420296581241 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH5) = N3.frac (98109958966923623383161) (39118581803294623262393651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39118581803294623262393651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (352067236229651609361542859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39118581803294623262393651 + (98109958966923623383161 : Int) * 9) * (352067236229651609361542859 : Int) = (40001571433996935872842100 : Int) * 9 * 39118581803294623262393651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH5)) = N3.frac (40001571433996935872842100) (352067236229651609361542859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (352067236229651609361542859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (352067236229651609361542859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40001571433996935872842100 : Int) * 352067236229651609361542859 = (40001571433996935872842100 : Int) * 352067236229651609361542859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH5)) = q11EdgeS002G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 4 1 q11EdgeS002G005082E2LogH5 q11EdgeS002G005082E2LogH4 q11EdgeS002G005082E2LogH5_exact hBridge32
theorem q11EdgeS002G005082E2LogH3_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 3 3 = q11EdgeS002G005082E2LogH3 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH3 = N3.frac (142167288138117429752522637571834050022077251117191) (973804008737033866757980582118714808081183508706237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH4 = N3.frac (40001571433996935872842100) (352067236229651609361542859) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (352067236229651609361542859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (139114858391004838108282940302673544011597644100891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (40001571433996935872842100 : Int) * (139114858391004838108282940302673544011597644100891 : Int) = (436061392444655949177099609880072287211372430900 : Int) * 3556234709390420296581241 * 352067236229651609361542859 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH4) = N3.frac (436061392444655949177099609880072287211372430900) (139114858391004838108282940302673544011597644100891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139114858391004838108282940302673544011597644100891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (973804008737033866757980582118714808081183508706237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 139114858391004838108282940302673544011597644100891 + (436061392444655949177099609880072287211372430900 : Int) * 7) * (973804008737033866757980582118714808081183508706237 : Int) = (142167288138117429752522637571834050022077251117191 : Int) * 7 * 139114858391004838108282940302673544011597644100891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH4)) = N3.frac (142167288138117429752522637571834050022077251117191) (973804008737033866757980582118714808081183508706237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (973804008737033866757980582118714808081183508706237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (973804008737033866757980582118714808081183508706237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142167288138117429752522637571834050022077251117191 : Int) * 973804008737033866757980582118714808081183508706237 = (142167288138117429752522637571834050022077251117191 : Int) * 973804008737033866757980582118714808081183508706237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH4)) = q11EdgeS002G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 3 2 q11EdgeS002G005082E2LogH4 q11EdgeS002G005082E2LogH3 q11EdgeS002G005082E2LogH4_exact hBridge32
theorem q11EdgeS002G005082E2LogH2_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 2 4 = q11EdgeS002G005082E2LogH2 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH2 = N3.frac (3532815750042519483602097694303937276164474452084600146266367114961609003872) (17315378080070859702881630065712979999759474087507132377216779051850369500585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH3 = N3.frac (142167288138117429752522637571834050022077251117191) (973804008737033866757980582118714808081183508706237) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (973804008737033866757980582118714808081183508706237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3463075616014171940576326013142595999951894817501426475443355810370073900117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (142167288138117429752522637571834050022077251117191 : Int) * (3463075616014171940576326013142595999951894817501426475443355810370073900117 : Int) = (13948026805669508605154336232268255242515926916634734164602260918307020751 : Int) * 3556234709390420296581241 * 973804008737033866757980582118714808081183508706237 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH3) = N3.frac (13948026805669508605154336232268255242515926916634734164602260918307020751) (3463075616014171940576326013142595999951894817501426475443355810370073900117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3463075616014171940576326013142595999951894817501426475443355810370073900117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17315378080070859702881630065712979999759474087507132377216779051850369500585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3463075616014171940576326013142595999951894817501426475443355810370073900117 + (13948026805669508605154336232268255242515926916634734164602260918307020751 : Int) * 5) * (17315378080070859702881630065712979999759474087507132377216779051850369500585 : Int) = (3532815750042519483602097694303937276164474452084600146266367114961609003872 : Int) * 5 * 3463075616014171940576326013142595999951894817501426475443355810370073900117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH3)) = N3.frac (3532815750042519483602097694303937276164474452084600146266367114961609003872) (17315378080070859702881630065712979999759474087507132377216779051850369500585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17315378080070859702881630065712979999759474087507132377216779051850369500585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17315378080070859702881630065712979999759474087507132377216779051850369500585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3532815750042519483602097694303937276164474452084600146266367114961609003872 : Int) * 17315378080070859702881630065712979999759474087507132377216779051850369500585 = (3532815750042519483602097694303937276164474452084600146266367114961609003872 : Int) * 17315378080070859702881630065712979999759474087507132377216779051850369500585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH3)) = q11EdgeS002G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 2 3 q11EdgeS002G005082E2LogH3 q11EdgeS002G005082E2LogH2 q11EdgeS002G005082E2LogH3_exact hBridge32
theorem q11EdgeS002G005082E2LogH1_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 1 5 = q11EdgeS002G005082E2LogH1 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH1 = N3.frac (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161) (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH2 = N3.frac (3532815750042519483602097694303937276164474452084600146266367114961609003872) (17315378080070859702881630065712979999759474087507132377216779051850369500585) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17315378080070859702881630065712979999759474087507132377216779051850369500585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (3532815750042519483602097694303937276164474452084600146266367114961609003872 : Int) * (61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985 : Int) = (346604408274373090526596052234727326231903838466989224570024805930857721472607731445140335788599392 : Int) * 3556234709390420296581241 * 17315378080070859702881630065712979999759474087507132377216779051850369500585 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH2) = N3.frac (346604408274373090526596052234727326231903838466989224570024805930857721472607731445140335788599392) (61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985 + (346604408274373090526596052234727326231903838466989224570024805930857721472607731445140335788599392 : Int) * 3) * (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 : Int) = (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161 : Int) * 3 * 61577548534566047500294664574998434934748236045152219455005051484295286356111251285769328492049525985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH2)) = N3.frac (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161) (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161 : Int) * 184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 = (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161 : Int) * 184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH2)) = q11EdgeS002G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 1 4 q11EdgeS002G005082E2LogH2 q11EdgeS002G005082E2LogH1 q11EdgeS002G005082E2LogH2_exact hBridge32
theorem q11EdgeS002G005082E2LogH0_exact : hsum (q11EdgeS002G005082E2LogY ^ 2) 0 6 = q11EdgeS002G005082E2LogH0 := by
  have hBridge1 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt2 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge6 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge8 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G005082E2LogH0 = N3.frac (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692) (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G005082E2LogH1 = N3.frac (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161) (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955) := rfl
  have hInt19 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98109958966923623383161 : Int) * (62617361759389166771874452731702616913443947560553187128715125902087859520529074480104749499415324161 : Int) * (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) = (2047795597610227858908785496627233959942134606060093742602859190053956205147520127565616907957774996781870926806343441284307 : Int) * 3556234709390420296581241 * 184732645603698142500883993724995304804244708135456658365015154452885859068333753857307985476148577955 := rfl
  have hBridge23 : ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH1) = N3.frac (2047795597610227858908785496627233959942134606060093742602859190053956205147520127565616907957774996781870926806343441284307) (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 + (2047795597610227858908785496627233959942134606060093742602859190053956205147520127565616907957774996781870926806343441284307 : Int) * 1) * (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) = (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692 : Int) * 1 * 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH1)) = N3.frac (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692) (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692 : Int) * 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 = (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692 : Int) * 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G005082E2LogY ^ 2) * q11EdgeS002G005082E2LogH1)) = q11EdgeS002G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 0 5 q11EdgeS002G005082E2LogH1 q11EdgeS002G005082E2LogH0 q11EdgeS002G005082E2LogH1_exact hBridge32
theorem q11EdgeS002G005082E2LogP0_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G005082E2LogP0 := by
  have hBridge1 : q11EdgeS002G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G005082E2LogP1_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G005082E2LogP1 := by
  have hBridge1 : q11EdgeS002G005082E2LogP1 = N3.frac (98109958966923623383161) (3556234709390420296581241) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98109958966923623383161 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP0 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98109958966923623383161 : Int) * 3556234709390420296581241 = (98109958966923623383161 : Int) * 3556234709390420296581241 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP0 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 0 q11EdgeS002G005082E2LogP0 q11EdgeS002G005082E2LogP1 q11EdgeS002G005082E2LogP0_exact hBridge19
theorem q11EdgeS002G005082E2LogP2_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G005082E2LogP2 := by
  have hBridge1 : q11EdgeS002G005082E2LogP2 = N3.frac (9625564048491437093600780690896973771418351921) (12646805308273167100752994572970322182872513100081) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP1 = N3.frac (98109958966923623383161) (3556234709390420296581241) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12646805308273167100752994572970322182872513100081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98109958966923623383161 : Int) * (98109958966923623383161 : Int) * (12646805308273167100752994572970322182872513100081 : Int) = (9625564048491437093600780690896973771418351921 : Int) * 3556234709390420296581241 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP1 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (9625564048491437093600780690896973771418351921) (12646805308273167100752994572970322182872513100081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12646805308273167100752994572970322182872513100081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12646805308273167100752994572970322182872513100081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9625564048491437093600780690896973771418351921 : Int) * 12646805308273167100752994572970322182872513100081 = (9625564048491437093600780690896973771418351921 : Int) * 12646805308273167100752994572970322182872513100081 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP1 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 1 q11EdgeS002G005082E2LogP1 q11EdgeS002G005082E2LogP2 q11EdgeS002G005082E2LogP1_exact hBridge19
theorem q11EdgeS002G005082E2LogP3_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G005082E2LogP3 := by
  have hBridge1 : q11EdgeS002G005082E2LogP3 = N3.frac (944363693830990123486843447756197588532669836499111373372756923402281) (44975008000184051176315922248605142856518114513005538642121504030780180521) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP2 = N3.frac (9625564048491437093600780690896973771418351921) (12646805308273167100752994572970322182872513100081) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (12646805308273167100752994572970322182872513100081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44975008000184051176315922248605142856518114513005538642121504030780180521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9625564048491437093600780690896973771418351921 : Int) * (98109958966923623383161 : Int) * (44975008000184051176315922248605142856518114513005538642121504030780180521 : Int) = (944363693830990123486843447756197588532669836499111373372756923402281 : Int) * 12646805308273167100752994572970322182872513100081 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP2 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (944363693830990123486843447756197588532669836499111373372756923402281) (44975008000184051176315922248605142856518114513005538642121504030780180521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44975008000184051176315922248605142856518114513005538642121504030780180521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44975008000184051176315922248605142856518114513005538642121504030780180521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (944363693830990123486843447756197588532669836499111373372756923402281 : Int) * 44975008000184051176315922248605142856518114513005538642121504030780180521 = (944363693830990123486843447756197588532669836499111373372756923402281 : Int) * 44975008000184051176315922248605142856518114513005538642121504030780180521 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP2 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 2 q11EdgeS002G005082E2LogP2 q11EdgeS002G005082E2LogP3 q11EdgeS002G005082E2LogP2_exact hBridge19
theorem q11EdgeS002G005082E2LogP4_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G005082E2LogP4 := by
  have hBridge1 : q11EdgeS002G005082E2LogP4 = N3.frac (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241) (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP3 = N3.frac (944363693830990123486843447756197588532669836499111373372756923402281) (44975008000184051176315922248605142856518114513005538642121504030780180521) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (44975008000184051176315922248605142856518114513005538642121504030780180521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (944363693830990123486843447756197588532669836499111373372756923402281 : Int) * (98109958966923623383161 : Int) * (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 : Int) = (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241 : Int) * 44975008000184051176315922248605142856518114513005538642121504030780180521 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP3 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241) (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241 : Int) * 159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 = (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241 : Int) * 159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP3 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 3 q11EdgeS002G005082E2LogP3 q11EdgeS002G005082E2LogP4 q11EdgeS002G005082E2LogP3_exact hBridge19
theorem q11EdgeS002G005082E2LogP5_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G005082E2LogP5 := by
  have hBridge1 : q11EdgeS002G005082E2LogP5 = N3.frac (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801) (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP4 = N3.frac (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241) (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (92651483251610864744276081383027805694217734580379480269228212744134872821543946511804390241 : Int) * (98109958966923623383161 : Int) * (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 : Int) = (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801 : Int) * 159941684505366357143622505389606324505839574143252518064948185673494250275613639703296957122206561 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP4 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801) (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801 : Int) * 568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 = (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801 : Int) * 568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP4 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 4 q11EdgeS002G005082E2LogP4 q11EdgeS002G005082E2LogP5 q11EdgeS002G005082E2LogP4_exact hBridge19
theorem q11EdgeS002G005082E2LogP6_exact : (q11EdgeS002G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G005082E2LogP6 := by
  have hBridge1 : q11EdgeS002G005082E2LogP6 = N3.frac (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961) (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441) := rfl
  have hBridge2 : q11EdgeS002G005082E2LogP5 = N3.frac (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801) (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201) := rfl
  have hBridge3 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hInt4 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge8 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge10 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge9.trans hBridge8
  have hInt11 : (568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9090033220040153269876439983762307598893526992931537562190881821074078038668432539934342450847833246543045112131801 : Int) * (98109958966923623383161 : Int) * (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 : Int) = (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961 : Int) * 568790169916355815935328863048096038912571951946215652821839548598917448869967174722635730971122224626060969373430519722201 * 3556234709390420296581241 := rfl
  have hBridge15 : (q11EdgeS002G005082E2LogP5 * (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961) (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961 : Int) * 2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 = (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961 : Int) * 2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 := rfl
  have hBridge19 : (q11EdgeS002G005082E2LogP5 * (q11EdgeS002G005082E2LogY ^ 2)) = q11EdgeS002G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2LogY ^ 2) 5 q11EdgeS002G005082E2LogP5 q11EdgeS002G005082E2LogP6 q11EdgeS002G005082E2LogP5_exact hBridge19
def q11EdgeS002G005082E2LogPositive : QI := ⟨((-1892913141179 : Rat) / 1099511627776), ((-1892913140845 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082E2LogPositive_exact : logPos q11EdgeS002G005082E2LogArgument q11EdgeS002G005082E2LogK = q11EdgeS002G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G005082E2LogArgument q11EdgeS002G005082E2LogK q11EdgeS002G005082E2LogDown q11EdgeS002G005082E2LogUp q11EdgeS002G005082E2LogY q11EdgeS002G005082E2LogH0 q11EdgeS002G005082E2LogP6 q11EdgeS002G005082E2LogPositive
    q11EdgeS002G005082E2LogDown_exact q11EdgeS002G005082E2LogUp_exact q11EdgeS002G005082E2LogY_exact q11EdgeS002G005082E2LogH0_exact q11EdgeS002G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2LogDown = N3.frac (786286534645) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G005082E2LogUp = N3.frac (393143267323) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G005082E2LogY = N3.frac (-313225093131) (1885798162421) := rfl
  have hBridge7 : q11EdgeS002G005082E2LogH0 = N3.frac (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692) (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385) := rfl
  have hBridge8 : q11EdgeS002G005082E2LogP6 = N3.frac (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961) (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (786286534645 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 786286534644 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1885798162421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1885798162420 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-313225093131 : Int) * 1 < (0 : Int) * 1885798162421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313225093130 rfl
  have hBridge16 : q11EdgeS002G005082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G005082E2LogY) = N3.frac (313225093131) (1885798162421) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-313225093131) (1885798162421))
  have hInt18 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-313225093131 : Int) * (221032011015407216994010397770144208941282336105353120079011085400637174020084882395780373331839831477815344135577093534331692 : Int) * (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) = (-69232772235233143418838432710735774576933482637164474864389673302995973279181740952943489838287479982214056527286949812721342172544807652 : Int) * 1885798162421 * 218984215417796989135101612273516974981340201499293026336408226210583217814937362268214756423882056481033473208770750093047385 := rfl
  have hBridge22 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0) = N3.frac (-69232772235233143418838432710735774576933482637164474864389673302995973279181740952943489838287479982214056527286949812721342172544807652) (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69232772235233143418838432710735774576933482637164474864389673302995973279181740952943489838287479982214056527286949812721342172544807652 : Int) * (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) = (-138465544470466286837676865421471549153866965274328949728779346605991946558363481905886979676574959964428113054573899625442684345089615304 : Int) * 1 * 412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) = N3.frac (-138465544470466286837676865421471549153866965274328949728779346605991946558363481905886979676574959964428113054573899625442684345089615304) (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3814500768712627787051807415796243648008082125615825915909665175243485655109067124475435655744045485698201721211096719067645492942979172015740909163275048478661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (313225093131 : Int) * (891822786226112053415667615804469958991163034729288900255270190181377443126888050397371363228939849339610733399916326427959984644556002961 : Int) * (3814500768712627787051807415796243648008082125615825915909665175243485655109067124475435655744045485698201721211096719067645492942979172015740909163275048478661 : Int) = (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 1885798162421 * 2022751344616619406254469902152291852324950593406624455117841121132068715587424671173865461207214882485373986532050862576698216019466680905347831441 := rfl
  have hBridge32 : ((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) = N3.frac (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891) (3814500768712627787051807415796243648008082125615825915909665175243485655109067124475435655744045485698201721211096719067645492942979172015740909163275048478661) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1885798162421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-313225093131 : Int) * (-313225093131 : Int) * (3556234709390420296581241 : Int) = (98109958966923623383161 : Int) * 1885798162421 * 1885798162421 := rfl
  have hBridge37 : (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) = N3.frac (98109958966923623383161) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G005082E2LogY ^ 2) = (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogY) := pow_two q11EdgeS002G005082E2LogY
  have hBridge39 : (q11EdgeS002G005082E2LogY ^ 2) = N3.frac (98109958966923623383161) (3556234709390420296581241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3556234709390420296581241 - (98109958966923623383161 : Int) * 1) * (3556234709390420296581241 : Int) = (3458124750423496673198080 : Int) * 1 * 3556234709390420296581241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2)) = N3.frac (3458124750423496673198080) (3556234709390420296581241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3814500768712627787051807415796243648008082125615825915909665175243485655109067124475435655744045485698201721211096719067645492942979172015740909163275048478661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3556234709390420296581241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3709265725336696146851064464202338082059329578476175729227064530352845039312748755626789203814996885717552705850038390986742269882765031609445109950360248647680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3458124750423496673198080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 3556234709390420296581241 * (3709265725336696146851064464202338082059329578476175729227064530352845039312748755626789203814996885717552705850038390986742269882765031609445109950360248647680 : Int) = (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 3814500768712627787051807415796243648008082125615825915909665175243485655109067124475435655744045485698201721211096719067645492942979172015740909163275048478661 * (3458124750423496673198080 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))) = N3.frac (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891) (3709265725336696146851064464202338082059329578476175729227064530352845039312748755626789203814996885717552705850038390986742269882765031609445109950360248647680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3709265725336696146851064464202338082059329578476175729227064530352845039312748755626789203814996885717552705850038390986742269882765031609445109950360248647680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * (1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 : Int) = (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 1 * 3709265725336696146851064464202338082059329578476175729227064530352845039312748755626789203814996885717552705850038390986742269882765031609445109950360248647680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2)))) = N3.frac (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891) (1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G005082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G005082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G005082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G005082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((393143267323 : Int) * 1099511627776 - (786286534645 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786286534645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (786286534645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (786286534645 : Int) = (1 : Int) * 1099511627776 * (786286534645 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) / q11EdgeS002G005082E2LogDown) = N3.frac (1) (786286534645) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138465544470466286837676865421471549153866965274328949728779346605991946558363481905886979676574959964428113054573899625442684345089615304 : Int) * 1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 - (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085) * (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) = (-47883112662927758994922970110501613562516767755719726014977675621628404543989224466496782219409464122604655901572301952347943378006683598041043253206457389730239 : Int) * 412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 * 1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) = N3.frac (-47883112662927758994922970110501613562516767755719726014977675621628404543989224466496782219409464122604655901572301952347943378006683598041043253206457389730239) (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G005082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-47883112662927758994922970110501613562516767755719726014977675621628404543989224466496782219409464122604655901572301952347943378006683598041043253206457389730239 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680) * (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Int) = (-23446586397334590819116095548149172374416864308763587830072010764394863765827783598800993079536076055527604269727179592309211525005039431186557565073190897883851655062048884623 : Int) * 142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogK : Rat) * L2.hi)) = N3.frac (-23446586397334590819116095548149172374416864308763587830072010764394863765827783598800993079536076055527604269727179592309211525005039431186557565073190897883851655062048884623) (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138465544470466286837676865421471549153866965274328949728779346605991946558363481905886979676574959964428113054573899625442684345089615304 : Int) * 1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 + (279341275272021851955164135614895830391098792359086103155861574993130031405282165435927666804977113183796680816476003613005162752632383959604336760891 : Int) * 412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085) * (28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136 : Int) = (-9576622523981840520606320981881267335564561975098102398335683147125144399009439926016665748455320686927636094253522621322127764320777706827131224685477905710605 : Int) * 412960031034085978891001122534512731462761982751220658195818590757225920338110068610616168200352887471167457416091215025722573401079319085 * 1854632862668348073425532232101169041029664789238087864613532265176422519656374377813394601907498442858776352925019195493371134941382515804722554975180124323840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) = N3.frac (-9576622523981840520606320981881267335564561975098102398335683147125144399009439926016665748455320686927636094253522621322127764320777706827131224685477905710605) (28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786286534645 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9576622523981840520606320981881267335564561975098102398335683147125144399009439926016665748455320686927636094253522621322127764320777706827131224685477905710605 : Int) * 786286534645 + (1 : Int) * 28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136) * (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) = (-47883112619727580860660118768930023470016343744246665032804958191328184949415087686041274699946397984313254946547195071662380575696598191579332778370414307391041 : Int) * 28561346085092560330753196374358003231856837754266553115048396883716906802708165418326276869375476020025155835045295610597915478097290743392727346617773914587136 * 786286534645 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) / q11EdgeS002G005082E2LogDown)) = N3.frac (-47883112619727580860660118768930023470016343744246665032804958191328184949415087686041274699946397984313254946547195071662380575696598191579332778370414307391041) (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G005082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-47883112619727580860660118768930023470016343744246665032804958191328184949415087686041274699946397984313254946547195071662380575696598191579332778370414307391041 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680) * (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Int) = (-23446586393214700784006721997503104211898557960419105311447582415105648189109966220824320278757672983888098528253136543366091106393461599673373052971348400079865556441998669937 : Int) * 142806730425462801653765981871790016159284188771332765575241984418584534013540827091631384346877380100125779175226478052989577390486453716963636733088869572935680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) / q11EdgeS002G005082E2LogDown)) + ((q11EdgeS002G005082E2LogK : Rat) * L2.lo)) = N3.frac (-23446586393214700784006721997503104211898557960419105311447582415105648189109966220824320278757672983888098528253136543366091106393461599673373052971348400079865556441998669937) (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1892913141179 : Int) * 13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 ≤ (-23446586397334590819116095548149172374416864308763587830072010764394863765827783598800993079536076055527604269727179592309211525005039431186557565073190897883851655062048884623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6788453273437827332026621786928484905224468682691104414467667642793555333548077674567209450183061393422453069582204754487569948212399074543476853219647230214960586480053911552 rfl
  have hInt115 : (-23446586397334590819116095548149172374416864308763587830072010764394863765827783598800993079536076055527604269727179592309211525005039431186557565073190897883851655062048884623 : Int) * 1099511627776 < ((-1892913141179 : Int)+1) * 13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6830657828233658726567698688820532443950430301391381316203450561188276599811147321201469629528602815955386893875520584733390419990425872524130714862100737785039413519946088447 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogK : Rat) * L2.hi))) = N3.frac (-1892913141179) 1099511627776 := root129_rdn_cert (-1892913141179 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1892913140845 : Int)-1) * 13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 < (-23446586393214700784006721997503104211898557960419105311447582415105648189109966220824320278757672983888098528253136543366091106393461599673373052971348400079865556441998669937 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491455178062072686617085187258032096859563824344806825451417076025514205957918624003997070390178546824651633508034698306234743449463807559372531232034561222039486742174629887 rfl
  have hInt119 : (-23446586393214700784006721997503104211898557960419105311447582415105648189109966220824320278757672983888098528253136543366091106393461599673373052971348400079865556441998669937 : Int) * 1099511627776 ≤ (-1892913140845 : Int) * 13619111101671486058594320475749017349174898984082485730671118203981831933359224995768679079711664209377839963457725339220960368202824947067607568081747968000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12127655923609413371977235288490985252315335159737678905219701127956317727401306371764682009321485662553188329949690640914725624753361139508235036849713406777960513257825370112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) / q11EdgeS002G005082E2LogDown)) + ((q11EdgeS002G005082E2LogK : Rat) * L2.lo))) = N3.frac (-1892913140845) 1099511627776 := root129_rup_cert (-1892913140845 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G005082E2LogPositive.lo = N3.frac (-1892913141179) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G005082E2LogPositive.hi = N3.frac (-1892913140845) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1892913141179 : Int) * 1099511627776 = (-1892913141179 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogK : Rat) * L2.hi))) = q11EdgeS002G005082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1892913140845 : Int) * 1099511627776 = (-1892913140845 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G005082E2LogY * q11EdgeS002G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G005082E2LogY) * q11EdgeS002G005082E2LogP6) / ((1 : Rat) - (q11EdgeS002G005082E2LogY ^ 2))))) + ((q11EdgeS002G005082E2LogUp - q11EdgeS002G005082E2LogDown) / q11EdgeS002G005082E2LogDown)) + ((q11EdgeS002G005082E2LogK : Rat) * L2.lo))) = q11EdgeS002G005082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G005082E2LogValue : QI := ⟨((-1892913141179 : Rat) / 1099511627776), ((-1892913140845 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G005082E2LogValue_exact : logI q11EdgeS002G005082E2LogArgument = q11EdgeS002G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G005082E2LogArgument q11EdgeS002G005082E2LogK q11EdgeS002G005082E2LogPositive q11EdgeS002G005082E2LogValue q11EdgeS002G005082E2LogK_exact q11EdgeS002G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2LogArgument = N3.frac (7213050949232904654414093002205167905921) (40345767304782582385052394276048025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40345767304782582385052394276048025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40345767304782582385052394276048024999999 rfl
  have hInt7 : (0 : Int) * 40345767304782582385052394276048025000000 < (7213050949232904654414093002205167905921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7213050949232904654414093002205167905920 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082E2LogPositive.lo = N3.frac (-1892913141179) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G005082E2LogPositive.hi = N3.frac (-1892913140845) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G005082E2LogValue.lo = N3.frac (-1892913141179) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G005082E2LogValue.hi = N3.frac (-1892913140845) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1892913141179 : Int) * 1099511627776 = (-1892913141179 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G005082E2LogPositive.lo = q11EdgeS002G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1892913140845 : Int) * 1099511627776 = (-1892913140845 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G005082E2LogPositive.hi = q11EdgeS002G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G005082E2AtanMagnitude : Rat := ((79425327261298241089 : Rat) / 30077705010000000000)
def q11EdgeS002G005082E2AtanReduced : Rat := ((30077705010000000000 : Rat) / 79425327261298241089)
def q11EdgeS002G005082E2AtanRatio : Rat := ((-19269917241298241089 : Rat) / 188928359532596482178)
def q11EdgeS002G005082E2AtanDown : Rat := ((-28036418309 : Rat) / 274877906944)
def q11EdgeS002G005082E2AtanUp : Rat := ((-112145673235 : Rat) / 1099511627776)
def q11EdgeS002G005082E2AtanIndex : Nat := 2
theorem q11EdgeS002G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G005082E2AtanArgument = q11EdgeS002G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G005082E2AtanArgument = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (0 : Int) * 30077705010000000000 ≤ (79425327261298241089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79425327261298241089 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G005082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G005082E2AtanMagnitude = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79425327261298241089 : Int) * 30077705010000000000 = (79425327261298241089 : Int) * 30077705010000000000 := rfl
  have hBridge11 : q11EdgeS002G005082E2AtanArgument = q11EdgeS002G005082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G005082E2AtanMagnitude = q11EdgeS002G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G005082E2AtanMagnitude = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt5 : (1 : Int) * 30077705010000000000 < (79425327261298241089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49347622251298241088 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (30077705010000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 30077705010000000000 * (79425327261298241089 : Int) = (30077705010000000000 : Int) * 1 * (79425327261298241089 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G005082E2AtanMagnitude) = N3.frac (30077705010000000000) (79425327261298241089) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G005082E2AtanReduced = N3.frac (30077705010000000000) (79425327261298241089) := rfl
  have hInt14 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (30077705010000000000 : Int) * 79425327261298241089 = (30077705010000000000 : Int) * 79425327261298241089 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G005082E2AtanMagnitude) = q11EdgeS002G005082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G005082E2AtanIndex_exact : atIdx q11EdgeS002G005082E2AtanReduced = q11EdgeS002G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G005082E2AtanReduced = N3.frac (30077705010000000000) (79425327261298241089) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (79425327261298241089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79425327261298241088 rfl
  have hInt12 : (1 : Int) * 79425327261298241089 ≤ (30077705010000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161196312818701758911 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G005082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (79425327261298241089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79425327261298241088 rfl
  have hInt24 : (3 : Int) * 79425327261298241089 ≤ (30077705010000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2345658296105276733 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G005082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (79425327261298241089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79425327261298241088 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (30077705010000000000 : Int) * 8 < (5 : Int) * 79425327261298241089 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156504996226491205444 rfl
  have hBridge37 : q11EdgeS002G005082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G005082E2AtanIndex]
theorem q11EdgeS002G005082E2AtanRatio_exact : (q11EdgeS002G005082E2AtanReduced - (q11EdgeS002G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G005082E2AtanReduced * ((q11EdgeS002G005082E2AtanIndex : Rat) / 4)) = q11EdgeS002G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G005082E2AtanReduced = N3.frac (30077705010000000000) (79425327261298241089) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G005082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G005082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G005082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158850654522596482178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((30077705010000000000 : Int) * 2 - (1 : Int) * 79425327261298241089) * (158850654522596482178 : Int) = (-19269917241298241089 : Int) * 79425327261298241089 * 2 := rfl
  have hBridge16 : (q11EdgeS002G005082E2AtanReduced - ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-19269917241298241089) (158850654522596482178) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (30077705010000000000 : Int) * (1 : Int) * (79425327261298241089 : Int) = (15038852505000000000 : Int) * 79425327261298241089 * 2 := rfl
  have hBridge22 : (q11EdgeS002G005082E2AtanReduced * ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (15038852505000000000) (79425327261298241089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 79425327261298241089 + (15038852505000000000 : Int) * 1) * (79425327261298241089 : Int) = (94464179766298241089 : Int) * 1 * 79425327261298241089 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G005082E2AtanReduced * ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (94464179766298241089) (79425327261298241089) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (158850654522596482178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (79425327261298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188928359532596482178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (94464179766298241089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-19269917241298241089 : Int) * 79425327261298241089 * (188928359532596482178 : Int) = (-19269917241298241089 : Int) * 158850654522596482178 * (94464179766298241089 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G005082E2AtanReduced - ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082E2AtanReduced * ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-19269917241298241089) (188928359532596482178) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G005082E2AtanRatio = N3.frac (-19269917241298241089) (188928359532596482178) := rfl
  have hInt35 : (188928359532596482178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (188928359532596482178 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-19269917241298241089 : Int) * 188928359532596482178 = (-19269917241298241089 : Int) * 188928359532596482178 := rfl
  have hBridge38 : ((q11EdgeS002G005082E2AtanReduced - ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G005082E2AtanReduced * ((q11EdgeS002G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G005082E2AtanDown_exact : rdn q11EdgeS002G005082E2AtanRatio = q11EdgeS002G005082E2AtanDown := by
  have hBridge1 : q11EdgeS002G005082E2AtanRatio = N3.frac (-19269917241298241089) (188928359532596482178) := rfl
  have hInt2 : 0 < (188928359532596482178 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-112145673236 : Int) * 188928359532596482178 ≤ (-19269917241298241089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67454349725008699944 rfl
  have hInt4 : (-19269917241298241089 : Int) * 1099511627776 < ((-112145673236 : Int)+1) * 188928359532596482178 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121474009807587782233 rfl
  have hBridge5 : (rdn q11EdgeS002G005082E2AtanRatio) = N3.frac (-112145673236) 1099511627776 := root129_rdn_cert (-112145673236 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112145673236 : Int) * 274877906944 = (-28036418309 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G005082E2AtanRatio) = q11EdgeS002G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G005082E2AtanUp_exact : rup q11EdgeS002G005082E2AtanRatio = q11EdgeS002G005082E2AtanUp := by
  have hBridge1 : q11EdgeS002G005082E2AtanRatio = N3.frac (-19269917241298241089) (188928359532596482178) := rfl
  have hInt2 : 0 < (188928359532596482178 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-112145673235 : Int)-1) * 188928359532596482178 < (-19269917241298241089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67454349725008699943 rfl
  have hInt4 : (-19269917241298241089 : Int) * 1099511627776 ≤ (-112145673235 : Int) * 188928359532596482178 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121474009807587782234 rfl
  have hBridge5 : (rup q11EdgeS002G005082E2AtanRatio) = N3.frac (-112145673235) 1099511627776 := root129_rup_cert (-112145673235 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G005082E2AtanUp = N3.frac (-112145673235) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112145673235 : Int) * 1099511627776 = (-112145673235 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G005082E2AtanRatio) = q11EdgeS002G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G005082E2AtanH0 : Rat := ((8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G005082E2AtanH1 : Rat := ((37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G005082E2AtanH2 : Rat := ((296728396872048823067522906784381970195728431513540218215376031279101933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G005082E2AtanH3 : Rat := ((560655861376140611665103679425838254484079844815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G005082E2AtanH4 : Rat := ((824062134220682483835167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G005082E2AtanP1 : Rat := ((786040751597230419481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G005082E2AtanP2 : Rat := ((617860063171538896254464714415451224309361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G005082E2AtanP3 : Rat := ((485663188437268700546065865492483507469452379172285694545061641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G005082E2AtanP4 : Rat := ((381751057662338035522893657888215411678733705501775446933174508555654988311432228321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G005082E2AtanP5 : Rat := ((300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G005082E2AtanP6 : Rat := ((235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G005082E2AtanH6_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 6 0 = q11EdgeS002G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G005082E2AtanH5_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 5 1 = q11EdgeS002G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-786040751597230419481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH6)) = q11EdgeS002G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 5 0 q11EdgeS002G005082E2AtanH6 q11EdgeS002G005082E2AtanH5 q11EdgeS002G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b90d9663373d759 : q11EdgeS002G005082E2AtanH4 = N3.frac (824062134220682483835167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanH4_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 4 2 = q11EdgeS002G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH4 = N3.frac (824062134220682483835167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b90d9663373d759
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-786040751597230419481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-786040751597230419481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH5) = N3.frac (-786040751597230419481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-786040751597230419481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (824062134220682483835167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH5)) = N3.frac (824062134220682483835167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (824062134220682483835167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (824062134220682483835167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH5)) = q11EdgeS002G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 4 1 q11EdgeS002G005082E2AtanH5 q11EdgeS002G005082E2AtanH4 q11EdgeS002G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_da082344ef4f5228 : q11EdgeS002G005082E2AtanH3 = N3.frac (560655861376140611665103679425838254484079844815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanH3_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 3 3 = q11EdgeS002G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH3 = N3.frac (560655861376140611665103679425838254484079844815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_da082344ef4f5228
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH4 = N3.frac (824062134220682483835167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5b90d9663373d759
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-786040751597230419481 : Int) * (824062134220682483835167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-647746419345643033425366353737402789069688327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH4) = N3.frac (-647746419345643033425366353737402789069688327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-647746419345643033425366353737402789069688327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560655861376140611665103679425838254484079844815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH4)) = N3.frac (560655861376140611665103679425838254484079844815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560655861376140611665103679425838254484079844815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560655861376140611665103679425838254484079844815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH4)) = q11EdgeS002G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 3 2 q11EdgeS002G005082E2AtanH4 q11EdgeS002G005082E2AtanH3 q11EdgeS002G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6c6c522ebff1f33c : q11EdgeS002G005082E2AtanH2 = N3.frac (296728396872048823067522906784381970195728431513540218215376031279101933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanH2_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 2 4 = q11EdgeS002G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH2 = N3.frac (296728396872048823067522906784381970195728431513540218215376031279101933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c6c522ebff1f33c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH3 = N3.frac (560655861376140611665103679425838254484079844815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_da082344ef4f5228
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-786040751597230419481 : Int) * (560655861376140611665103679425838254484079844815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-440698354663494195148991300098338942712045168717929891020159832841015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH3) = N3.frac (-440698354663494195148991300098338942712045168717929891020159832841015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-440698354663494195148991300098338942712045168717929891020159832841015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296728396872048823067522906784381970195728431513540218215376031279101933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH3)) = N3.frac (296728396872048823067522906784381970195728431513540218215376031279101933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296728396872048823067522906784381970195728431513540218215376031279101933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296728396872048823067522906784381970195728431513540218215376031279101933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH3)) = q11EdgeS002G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 2 3 q11EdgeS002G005082E2AtanH3 q11EdgeS002G005082E2AtanH2 q11EdgeS002G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3096e17fa6afab99 : q11EdgeS002G005082E2AtanH1 = N3.frac (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanH1_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 1 5 = q11EdgeS002G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH1 = N3.frac (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3096e17fa6afab99
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH2 = N3.frac (296728396872048823067522906784381970195728431513540218215376031279101933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6c6c522ebff1f33c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-786040751597230419481 : Int) * (296728396872048823067522906784381970195728431513540218215376031279101933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-233240612097546532728480196243027653729922898178283350621907859630158078385842707434547956773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH2) = N3.frac (-233240612097546532728480196243027653729922898178283350621907859630158078385842707434547956773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-233240612097546532728480196243027653729922898178283350621907859630158078385842707434547956773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH2)) = N3.frac (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH2)) = q11EdgeS002G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 1 4 q11EdgeS002G005082E2AtanH2 q11EdgeS002G005082E2AtanH1 q11EdgeS002G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d470c95b1964545b : q11EdgeS002G005082E2AtanH0 = N3.frac (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanH0_exact : hsum (-q11EdgeS002G005082E2AtanDown ^ 2) 0 6 = q11EdgeS002G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge8 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (-786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G005082E2AtanH0 = N3.frac (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d470c95b1964545b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G005082E2AtanH1 = N3.frac (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_3096e17fa6afab99
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-786040751597230419481 : Int) * (37411184230563756341512396125562280762501213016768218561133967644438808341240619622834635551707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-29406715370734789439363980747302987699860306204891162095501703997059511621419911882513170727176959008798727475604067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH1) = N3.frac (-29406715370734789439363980747302987699860306204891162095501703997059511621419911882513170727176959008798727475604067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-29406715370734789439363980747302987699860306204891162095501703997059511621419911882513170727176959008798727475604067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH1)) = N3.frac (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G005082E2AtanDown ^ 2)) * q11EdgeS002G005082E2AtanH1)) = q11EdgeS002G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G005082E2AtanDown ^ 2) 0 5 q11EdgeS002G005082E2AtanH1 q11EdgeS002G005082E2AtanH0 q11EdgeS002G005082E2AtanH1_exact hBridge33
theorem q11EdgeS002G005082E2AtanP0_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b9294482112066e0 : q11EdgeS002G005082E2AtanP1 = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP1_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP1 = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9294482112066e0
  have hBridge2 : q11EdgeS002G005082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP0 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (786040751597230419481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (786040751597230419481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP0 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 0 q11EdgeS002G005082E2AtanP0 q11EdgeS002G005082E2AtanP1 q11EdgeS002G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_50a885b4b44877c4 : q11EdgeS002G005082E2AtanP2 = N3.frac (617860063171538896254464714415451224309361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP2_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP2 = N3.frac (617860063171538896254464714415451224309361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50a885b4b44877c4
  have hBridge2 : q11EdgeS002G005082E2AtanP1 = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b9294482112066e0
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (786040751597230419481 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (617860063171538896254464714415451224309361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP1 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (617860063171538896254464714415451224309361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (617860063171538896254464714415451224309361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (617860063171538896254464714415451224309361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP1 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 1 q11EdgeS002G005082E2AtanP1 q11EdgeS002G005082E2AtanP2 q11EdgeS002G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6bc290abd5fb4039 : q11EdgeS002G005082E2AtanP3 = N3.frac (485663188437268700546065865492483507469452379172285694545061641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP3_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP3 = N3.frac (485663188437268700546065865492483507469452379172285694545061641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6bc290abd5fb4039
  have hBridge2 : q11EdgeS002G005082E2AtanP2 = N3.frac (617860063171538896254464714415451224309361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_50a885b4b44877c4
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (617860063171538896254464714415451224309361 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (485663188437268700546065865492483507469452379172285694545061641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP2 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (485663188437268700546065865492483507469452379172285694545061641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (485663188437268700546065865492483507469452379172285694545061641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (485663188437268700546065865492483507469452379172285694545061641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP2 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 2 q11EdgeS002G005082E2AtanP2 q11EdgeS002G005082E2AtanP3 q11EdgeS002G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9e755149d9c04785 : q11EdgeS002G005082E2AtanP4 = N3.frac (381751057662338035522893657888215411678733705501775446933174508555654988311432228321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP4_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP4 = N3.frac (381751057662338035522893657888215411678733705501775446933174508555654988311432228321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e755149d9c04785
  have hBridge2 : q11EdgeS002G005082E2AtanP3 = N3.frac (485663188437268700546065865492483507469452379172285694545061641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6bc290abd5fb4039
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (485663188437268700546065865492483507469452379172285694545061641 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (381751057662338035522893657888215411678733705501775446933174508555654988311432228321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP3 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (381751057662338035522893657888215411678733705501775446933174508555654988311432228321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (381751057662338035522893657888215411678733705501775446933174508555654988311432228321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (381751057662338035522893657888215411678733705501775446933174508555654988311432228321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP3 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 3 q11EdgeS002G005082E2AtanP3 q11EdgeS002G005082E2AtanP4 q11EdgeS002G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e2c7e2e79261860e : q11EdgeS002G005082E2AtanP5 = N3.frac (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP5_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP5 = N3.frac (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2c7e2e79261860e
  have hBridge2 : q11EdgeS002G005082E2AtanP4 = N3.frac (381751057662338035522893657888215411678733705501775446933174508555654988311432228321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9e755149d9c04785
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (381751057662338035522893657888215411678733705501775446933174508555654988311432228321 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP4 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP4 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 4 q11EdgeS002G005082E2AtanP4 q11EdgeS002G005082E2AtanP5 q11EdgeS002G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b1cc32823c6ead1f : q11EdgeS002G005082E2AtanP6 = N3.frac (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanP6_exact : (q11EdgeS002G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G005082E2AtanP6 = N3.frac (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b1cc32823c6ead1f
  have hBridge2 : q11EdgeS002G005082E2AtanP5 = N3.frac (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e2c7e2e79261860e
  have hBridge3 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-28036418309 : Int) * (-28036418309 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (786040751597230419481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G005082E2AtanDown ^ 2) = (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanDown) := pow_two q11EdgeS002G005082E2AtanDown
  have hBridge10 : (q11EdgeS002G005082E2AtanDown ^ 2) = N3.frac (786040751597230419481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300071888287941838163273572750149174725259407525007641484432005281309039028884262738989130659053398321401 : Int) * (786040751597230419481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G005082E2AtanP5 * (q11EdgeS002G005082E2AtanDown ^ 2)) = N3.frac (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G005082E2AtanP5 * (q11EdgeS002G005082E2AtanDown ^ 2)) = q11EdgeS002G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G005082E2AtanDown ^ 2) 5 q11EdgeS002G005082E2AtanP5 q11EdgeS002G005082E2AtanP6 q11EdgeS002G005082E2AtanP5_exact hBridge19
def q11EdgeS002G005082E2AtanSeries : QI := ⟨((-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661 : Rat) / (45045 * 2 ^ 494)), ((-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G005082E2AtanShifted : QI := ⟨((79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867 : Rat) / (4295825958251953125 * 2 ^ 494)), ((15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G005082E2AtanPositive : QI := ⟨((53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Rat) / (859165191650390625 * 2 ^ 494)), ((265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS002G005082E2AtanValue : QI := ⟨((332270520437 : Rat) / 274877906944), ((664541040875 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_85c65d1ba814083c : q11EdgeS002G005082E2AtanSeries.lo = N3.frac (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef9d6a7d1bb15c51 : q11EdgeS002G005082E2AtanSeries.hi = N3.frac (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanSeries_exact : atser q11EdgeS002G005082E2AtanRatio = q11EdgeS002G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G005082E2AtanRatio q11EdgeS002G005082E2AtanDown q11EdgeS002G005082E2AtanUp q11EdgeS002G005082E2AtanH0 q11EdgeS002G005082E2AtanP6 q11EdgeS002G005082E2AtanSeries
    q11EdgeS002G005082E2AtanDown_exact q11EdgeS002G005082E2AtanUp_exact q11EdgeS002G005082E2AtanH0_exact q11EdgeS002G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2AtanDown = N3.frac (-28036418309) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G005082E2AtanUp = N3.frac (-112145673235) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G005082E2AtanH0 = N3.frac (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d470c95b1964545b
  have hBridge7 : q11EdgeS002G005082E2AtanP6 = N3.frac (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_b1cc32823c6ead1f
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-28036418309 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28036418308 rfl
  have hBridge11 : q11EdgeS002G005082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-28036418309 : Int) * (8503590251535944614969815640940048376962720729555282131932050586359904609518444761151888865096337584453386646675215773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-238410213420396272974749694718006142287223357272557549391360296603335015257796420374763948907320190101613763137901133474662787857 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) = N3.frac (-238410213420396272974749694718006142287223357272557549391360296603335015257796420374763948907320190101613763137901133474662787857) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G005082E2AtanDown) = N3.frac (28036418309) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-28036418309) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (28036418309 : Int) * (235868732603053966430843294663362483084806285787264696675863529961233907346530701363453882355085354683062160482019900489612881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) = N3.frac (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat)) = N3.frac (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-238410213420396272974749694718006142287223357272557549391360296603335015257796420374763948907320190101613763137901133474662787857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) - (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat))) = N3.frac (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-238410213420396272974749694718006142287223357272557549391360296603335015257796420374763948907320190101613763137901133474662787857 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (6612914453272887453756766328809777912262565750564354420912511709790508380161882963336949690737247077293962848323199003389340641190638229 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-234178963414274959266821143355984674389821857685902737078454102522923205818917210314345430493355122718926394165837514340937225023595222764737769247546691 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) + (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat))) = N3.frac (-234178963414274959266821143355984674389821857685902737078454102522923205818917210314345430493355122718926394165837514340937225023595222764737769247546691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-112145673235 : Int) * 274877906944 - (-28036418309 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS002G005082E2AtanUp - q11EdgeS002G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-234178963414274959266821143355984674389821857685902737078454102522923205818917210314345430493355122718926394165837514340937225023595222764737769247546691 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) + (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G005082E2AtanUp - q11EdgeS002G005082E2AtanDown)) = N3.frac (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G005082E2AtanSeries.lo = N3.frac (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85c65d1ba814083c
  have hBridge53 : q11EdgeS002G005082E2AtanSeries.hi = N3.frac (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef9d6a7d1bb15c51
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) - (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat))) = q11EdgeS002G005082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G005082E2AtanDown * q11EdgeS002G005082E2AtanH0) + (((-q11EdgeS002G005082E2AtanDown) * q11EdgeS002G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G005082E2AtanUp - q11EdgeS002G005082E2AtanDown)) = q11EdgeS002G005082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2536eb7042b54edb : q11EdgeS002G005082E2AtanShifted.lo = N3.frac (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5790ab6c783d427f : q11EdgeS002G005082E2AtanShifted.hi = N3.frac (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanShifted_exact : atanS q11EdgeS002G005082E2AtanReduced = q11EdgeS002G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G005082E2AtanReduced q11EdgeS002G005082E2AtanRatio q11EdgeS002G005082E2AtanIndex q11EdgeS002G005082E2AtanSeries q11EdgeS002G005082E2AtanShifted
    q11EdgeS002G005082E2AtanIndex_exact q11EdgeS002G005082E2AtanRatio_exact q11EdgeS002G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G005082E2AtanSeries.lo = N3.frac (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_85c65d1ba814083c
  have hBridge9 : q11EdgeS002G005082E2AtanSeries.hi = N3.frac (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef9d6a7d1bb15c51
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-234178963414320786763982324466039208780480509446834716659105513499060129525066058537419952342291047780283203288083161503476104792688710895381220370473661 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G005082E2AtanSeries.lo) = N3.frac (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-234178963412179570445323824163357839770537687173905311472555847033298903353503328923429077888156513062644699457953703282648952384554194532394668628057411 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G005082E2AtanSeries.hi) = N3.frac (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G005082E2AtanShifted.lo = N3.frac (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2536eb7042b54edb
  have hBridge21 : q11EdgeS002G005082E2AtanShifted.hi = N3.frac (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5790ab6c783d427f
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G005082E2AtanSeries.lo) = q11EdgeS002G005082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G005082E2AtanSeries.hi) = q11EdgeS002G005082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G005082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1bb1062cb633d0b1 : q11EdgeS002G005082E2AtanPositive.lo = N3.frac (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af37d38a4579e588 : q11EdgeS002G005082E2AtanPositive.hi = N3.frac (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G005082E2AtanPositive_exact : atanP q11EdgeS002G005082E2AtanMagnitude = q11EdgeS002G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G005082E2AtanMagnitude q11EdgeS002G005082E2AtanReduced q11EdgeS002G005082E2AtanShifted q11EdgeS002G005082E2AtanPositive
    q11EdgeS002G005082E2AtanReduced_exact q11EdgeS002G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2AtanMagnitude = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (1 : Int) * 30077705010000000000 < (79425327261298241089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49347622251298241088 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G005082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G005082E2AtanShifted.lo = N3.frac (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2536eb7042b54edb
  have hBridge24 : q11EdgeS002G005082E2AtanShifted.hi = N3.frac (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5790ab6c783d427f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) - (15907684153277970933341097933290537318652951989885062913972328774239282543547719457671312176246121932745906857275135385081213480664864618285434834967839126682807505929 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082E2AtanShifted.hi) = N3.frac (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (79538420766185652365588316979243602965845459936596783996388104973603498123889579735367873258797217277213229754030880150285869503972107874925000180602384520756718246867 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082E2AtanShifted.lo) = N3.frac (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G005082E2AtanPositive.lo = N3.frac (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bb1062cb633d0b1
  have hBridge46 : q11EdgeS002G005082E2AtanPositive.hi = N3.frac (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af37d38a4579e588
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G005082E2AtanShifted.hi) = q11EdgeS002G005082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G005082E2AtanShifted.lo) = q11EdgeS002G005082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G005082E2AtanValue_exact : atanI q11EdgeS002G005082E2AtanArgument = q11EdgeS002G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G005082E2AtanArgument q11EdgeS002G005082E2AtanMagnitude q11EdgeS002G005082E2AtanPositive q11EdgeS002G005082E2AtanValue
    q11EdgeS002G005082E2AtanMagnitude_exact q11EdgeS002G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2AtanArgument = N3.frac (79425327261298241089) (30077705010000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30077705010000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30077705009999999999 rfl
  have hInt7 : (0 : Int) * 30077705010000000000 ≤ (79425327261298241089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79425327261298241089 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G005082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G005082E2AtanPositive.lo = N3.frac (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1bb1062cb633d0b1
  have hBridge10 : q11EdgeS002G005082E2AtanPositive.hi = N3.frac (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af37d38a4579e588
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1329082081748 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 40416227373657609011623965577152906879333135222447749129981064985261091641951750161803218730547749915775401095076158489069683681124690720148443992255428900630491561984 rfl
  have hInt13 : (53118586291295481926695300918179809301815643079558897746389266161036680864757632433275928258936590596814053585499914701924369613275548664249354524537978000972594080759 : Int) * 1099511627776 < ((1329082081748 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3527261204149850382933549177857460696431115820159633835784786654215430225278356825171527648356936284504100190037516926032020714023290783483381313344571099369508438015 rfl
  have hBridge14 : (rdn q11EdgeS002G005082E2AtanPositive.lo) = N3.frac (1329082081748) 1099511627776 := root129_rdn_cert (1329082081748 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1329082081750 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206886499684107609114008460448441871789804431337891417353882879415117706203490198799190765934563524421889773146731595845870393399079818831203189217046193429902197260287 rfl
  have hInt17 : (265592931456681611935692264492553316621361453279498278494813975978841503491781326010355241963797098045260941119316987439749033497857800423126489226805400655111085319213 : Int) * 1099511627776 ≤ (1329082081750 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12830943204929687858779113326609966089016823875145497474946378782264903132660336135682965959959906579507733278836781229638128576660088686955937310953806570097802739712 rfl
  have hBridge18 : (rup q11EdgeS002G005082E2AtanPositive.hi) = N3.frac (1329082081750) 1099511627776 := root129_rup_cert (1329082081750 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G005082E2AtanValue.lo = N3.frac (332270520437) (274877906944) := rfl
  have hBridge20 : q11EdgeS002G005082E2AtanValue.hi = N3.frac (664541040875) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1329082081748 : Int) * 274877906944 = (332270520437 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G005082E2AtanPositive.lo) = q11EdgeS002G005082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1329082081750 : Int) * 549755813888 = (664541040875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G005082E2AtanPositive.hi) = q11EdgeS002G005082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G005082E2 : EV := ⟨⟨((-304999488215 : Rat) / 549755813888), ((-304999488181 : Rat) / 549755813888)⟩, ⟨((-1892913141179 : Rat) / 2199023255552), ((-1892913140845 : Rat) / 2199023255552)⟩, ⟨((332270520437 : Rat) / 274877906944), ((664541040875 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G005082E2AtU_exact : edge q11EdgeS002G005082E2U q11EdgeS002G005082Y = q11EdgeS002G005082E2 := by
  refine q11Edge082_exact q11EdgeS002G005082E2U q11EdgeS002G005082Y q11EdgeS002G005082E2LogArgument q11EdgeS002G005082E2AtanArgument q11EdgeS002G005082E2LogValue q11EdgeS002G005082E2AtanValue q11EdgeS002G005082E2
    q11EdgeS002G005082E2LogArgument_exact q11EdgeS002G005082E2AtanArgument_exact q11EdgeS002G005082E2LogValue_exact q11EdgeS002G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G005082E2U = N3.frac (79425327261298241089) (200862558245140805000) := rfl
  have hBridge5 : q11EdgeS002G005082Y = N3.frac (6015541002000000) (40172511649028161) := rfl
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
  have hInt17 : 0 < (200862558245140805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200862558245140804999 rfl
  have hInt18 : (0 : Int) * 200862558245140805000 ≤ (79425327261298241089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79425327261298241089 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G005082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40172511649028161 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40172511649028160 rfl
  have hInt22 : (0 : Int) * 40172511649028161 ≤ (6015541002000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6015541002000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G005082E2LogValue.lo = N3.frac (-1892913141179) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G005082E2LogValue.hi = N3.frac (-1892913140845) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1892913141179 : Int) * (2199023255552 : Int) = (-1892913141179 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) = N3.frac (-1892913141179) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1892913140845 : Int) * (2199023255552 : Int) = (-1892913140845 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) = N3.frac (-1892913140845) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G005082E2AtanValue.lo = N3.frac (332270520437) (274877906944) := rfl
  have hBridge37 : q11EdgeS002G005082E2AtanValue.hi = N3.frac (664541040875) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1892913141179 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4091936396731 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4091936396731) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79425327261298241089 : Int) * (-4091936396731 : Int) * (441701436750732753095737999360000 : Int) = (-325003387442777189150870789480059 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (-325003387442777189150870789480059) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6015541002000000 : Int) * (332270520437 : Int) * (86269811865377490839011328 : Int) = (15615522964411347327140625 : Int) * 40172511649028161 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.lo) = N3.frac (15615522964411347327140625) (86269811865377490839011328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86269811865377490839011328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-325003387442777189150870789480059 : Int) * 86269811865377490839011328 + (15615522964411347327140625 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (-245051909864991090835910789480059 : Int) * 441701436750732753095737999360000 * 86269811865377490839011328 := rfl
  have hBridge57 : ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.lo)) = N3.frac (-245051909864991090835910789480059) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1892913140845 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4091936396397 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4091936396397) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200862558245140805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79425327261298241089 : Int) * (-4091936396397 : Int) * (441701436750732753095737999360000 : Int) = (-325003387416249129845597176956333 : Int) * 200862558245140805000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (-325003387416249129845597176956333) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40172511649028161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6015541002000000 : Int) * (664541040875 : Int) * (172539623730754981678022656 : Int) = (31231045928869691068359375 : Int) * 40172511649028161 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.hi) = N3.frac (31231045928869691068359375) (172539623730754981678022656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172539623730754981678022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441701436750732753095737999360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-325003387416249129845597176956333 : Int) * 172539623730754981678022656 + (31231045928869691068359375 : Int) * 441701436750732753095737999360000) * (441701436750732753095737999360000 : Int) = (-245051909838342720710597176956333 : Int) * 441701436750732753095737999360000 * 172539623730754981678022656 := rfl
  have hBridge77 : ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.hi)) = N3.frac (-245051909838342720710597176956333) (441701436750732753095737999360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-609998976430 : Int) * 441701436750732753095737999360000 ≤ (-245051909864991090835910789480059 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333377760145944748315067302281216 rfl
  have hInt80 : (-245051909864991090835910789480059 : Int) * 1099511627776 < ((-609998976430 : Int)+1) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108323676604788004780670697078783 rfl
  have hBridge81 : (rdn ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.lo))) = N3.frac (-609998976430) 1099511627776 := root129_rdn_cert (-609998976430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441701436750732753095737999360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-609998976362 : Int)-1) * 441701436750732753095737999360000 < (-245051909838342720710597176956333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39574311907749499353535025774591 rfl
  have hInt84 : (-245051909838342720710597176956333 : Int) * 1099511627776 ≤ (-609998976362 : Int) * 441701436750732753095737999360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402127124842983253742202973585408 rfl
  have hBridge85 : (rup ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.hi))) = N3.frac (-609998976362) 1099511627776 := root129_rup_cert (-609998976362 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G005082E2.g.lo = N3.frac (-304999488215) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-609998976430 : Int) * 549755813888 = (-304999488215 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.lo))) = q11EdgeS002G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G005082E2.g.hi = N3.frac (-304999488181) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-609998976362 : Int) * 549755813888 = (-304999488181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G005082Y * q11EdgeS002G005082E2AtanValue.hi))) = q11EdgeS002G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G005082E2.l.lo = N3.frac (-1892913141179) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1892913141179 : Int) * 2199023255552 = (-1892913141179 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.lo) = q11EdgeS002G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G005082E2.l.hi = N3.frac (-1892913140845) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1892913140845 : Int) * 2199023255552 = (-1892913140845 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G005082E2LogValue.hi) = q11EdgeS002G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G005082E2.a.lo = N3.frac (332270520437) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (332270520437 : Int) * 274877906944 = (332270520437 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS002G005082E2AtanValue.lo = q11EdgeS002G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G005082E2.a.hi = N3.frac (664541040875) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (664541040875 : Int) * 549755813888 = (664541040875 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G005082E2AtanValue.hi = q11EdgeS002G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G005082E2_exact : edge (q11EdgeS002G005082X - 2) q11EdgeS002G005082Y = q11EdgeS002G005082E2 := by
  rw [q11EdgeS002G005082E2U_exact]
  exact q11EdgeS002G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
