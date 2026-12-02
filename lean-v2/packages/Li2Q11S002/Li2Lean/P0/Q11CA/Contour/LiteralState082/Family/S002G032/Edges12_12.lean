/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G032.Coordinates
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
def q11EdgeS002G032082F03U : Rat := ((29657323691059370303541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082F03LogArgument : Rat := ((880537817482007322318422745812604550477138681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082F03AtanArgument : Rat := ((29657323691059370303541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082F03U_exact : q11EdgeS002G032082X + frequencyEdge 3 = q11EdgeS002G032082F03U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 2 + (7 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (29657323691059370303541 : Int) * 5037412290602236045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G032082X + frequencyEdge 3) = N3.frac (29657323691059370303541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082F03U = N3.frac (29657323691059370303541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29657323691059370303541 : Int) * 5037412290602236045000 = (29657323691059370303541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X + frequencyEdge 3) = q11EdgeS002G032082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082F03LogArgument_exact : q11EdgeS002G032082F03U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082F03LogArgument := by
  have hBridge1 : q11EdgeS002G032082F03U = N3.frac (29657323691059370303541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29657323691059370303541 : Int) * (29657323691059370303541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (879556848516271392100500245812604550477138681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082F03U * q11EdgeS002G032082F03U) = N3.frac (879556848516271392100500245812604550477138681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03U ^ 2) = (q11EdgeS002G032082F03U * q11EdgeS002G032082F03U) := pow_two q11EdgeS002G032082F03U
  have hBridge8 : (q11EdgeS002G032082F03U ^ 2) = N3.frac (879556848516271392100500245812604550477138681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt10 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (198087754870000000 : Int) * (198087754870000000 : Int) * (1015020903420418664379626974155889681 : Int) = (39238758629437208716900000000000000 : Int) * 1007482458120447209 * 1007482458120447209 := rfl
  have hBridge14 : (q11EdgeS002G032082Y * q11EdgeS002G032082Y) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G032082Y ^ 2) = (q11EdgeS002G032082Y * q11EdgeS002G032082Y) := pow_two q11EdgeS002G032082Y
  have hBridge16 : (q11EdgeS002G032082Y ^ 2) = N3.frac (39238758629437208716900000000000000) (1015020903420418664379626974155889681) := hBridge15.trans hBridge14
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1015020903420418664379626974155889681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((879556848516271392100500245812604550477138681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082F03U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082F03LogArgument = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 = (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082F03U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082F03AtanArgument_exact : q11EdgeS002G032082F03U / q11EdgeS002G032082Y = q11EdgeS002G032082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G032082F03U = N3.frac (29657323691059370303541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29657323691059370303541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (29657323691059370303541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082F03U / q11EdgeS002G032082Y) = N3.frac (29657323691059370303541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082F03AtanArgument = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29657323691059370303541 : Int) * 990438774350000000000 = (29657323691059370303541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082F03U / q11EdgeS002G032082Y) = q11EdgeS002G032082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082F03LogK : Int := 5
def q11EdgeS002G032082F03LogDown : Rat := ((1192292648549 : Rat) / 1099511627776)
def q11EdgeS002G032082F03LogUp : Rat := ((596146324275 : Rat) / 549755813888)
def q11EdgeS002G032082F03LogY : Rat := ((92781020773 : Rat) / 2291804276325)
theorem q11EdgeS002G032082F03LogK_exact : logRed q11EdgeS002G032082F03LogArgument = q11EdgeS002G032082F03LogK := by
  have hBridge1 : q11EdgeS002G032082F03LogArgument = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6526909752138586157727710863344443466931721 : Int) * 880537817482007322318422745812604550477138681 + (-226485616155618049308320551003633647692968819 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082F03LogArgument.num = (880537817482007322318422745812604550477138681 : Int) ∧ q11EdgeS002G032082F03LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (6526909752138586157727710863344443466931721) (-226485616155618049308320551003633647692968819) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 880537817482007322318422745812604550477138681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (880537817482007322318422745812604550477138681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 880537817482007322318422745812604550477138681 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (812016722736334931503701579324711744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (880537817482007322318422745812604550477138681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082F03LogArgument / pow2z (5 : Int)) = N3.frac (880537817482007322318422745812604550477138681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (812016722736334931503701579324711744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812016722736334931503701579324711744799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (880537817482007322318422745812604550477138681 : Int) * 3 ≤ (4 : Int) * 812016722736334931503701579324711744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 606453438499317759059538079861033327768583957 rfl
  have hBridge42 : (q11EdgeS002G032082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (812016722736334931503701579324711744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812016722736334931503701579324711744799999999 rfl
  have hInt45 : (2 : Int) * 812016722736334931503701579324711744800000000 ≤ (880537817482007322318422745812604550477138681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017580006973352103947865078788390161831416043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G032082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G032082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 880537817482007322318422745812604550477138681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G032082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G032082F03LogDown_exact : rdn (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK) = q11EdgeS002G032082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogArgument = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812016722736334931503701579324711744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880537817482007322318422745812604550477138681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK) = N3.frac (880537817482007322318422745812604550477138681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812016722736334931503701579324711744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192292648549 : Int) * 812016722736334931503701579324711744800000000 ≤ (880537817482007322318422745812604550477138681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 584498474585232230945532059744530326003603456 rfl
  have hInt18 : (880537817482007322318422745812604550477138681 : Int) * 1099511627776 < ((1192292648549 : Int)+1) * 812016722736334931503701579324711744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 227518248151102700558169519580181418796396543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK)) = N3.frac (1192292648549) 1099511627776 := root129_rdn_cert (1192292648549 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F03LogDown = N3.frac (1192292648549) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192292648549 : Int) * 1099511627776 = (1192292648549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK)) = q11EdgeS002G032082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F03LogUp_exact : rup (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK) = q11EdgeS002G032082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G032082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogArgument = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (812016722736334931503701579324711744800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880537817482007322318422745812604550477138681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (880537817482007322318422745812604550477138681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK) = N3.frac (880537817482007322318422745812604550477138681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (812016722736334931503701579324711744800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192292648550 : Int)-1) * 812016722736334931503701579324711744800000000 < (880537817482007322318422745812604550477138681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584498474585232230945532059744530326003603455 rfl
  have hInt18 : (880537817482007322318422745812604550477138681 : Int) * 1099511627776 ≤ (1192292648550 : Int) * 812016722736334931503701579324711744800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227518248151102700558169519580181418796396544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK)) = N3.frac (1192292648550) 1099511627776 := root129_rup_cert (1192292648550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F03LogUp = N3.frac (596146324275) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192292648550 : Int) * 549755813888 = (596146324275 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082F03LogArgument / pow2z q11EdgeS002G032082F03LogK)) = q11EdgeS002G032082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F03LogY_exact : logCoordinate q11EdgeS002G032082F03LogDown = q11EdgeS002G032082F03LogY := by
  have hBridge1 : q11EdgeS002G032082F03LogDown = N3.frac (1192292648549) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192292648549 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92781020773 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082F03LogDown - (1 : Rat)) = N3.frac (92781020773) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192292648549 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291804276325 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082F03LogDown + (1 : Rat)) = N3.frac (2291804276325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92781020773 : Int) * 1099511627776 * (2291804276325 : Int) = (92781020773 : Int) * 1099511627776 * (2291804276325 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082F03LogDown - (1 : Rat)) / (q11EdgeS002G032082F03LogDown + (1 : Rat))) = N3.frac (92781020773) (2291804276325) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082F03LogDown = ((q11EdgeS002G032082F03LogDown - (1 : Rat)) / (q11EdgeS002G032082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082F03LogDown = N3.frac (92781020773) (2291804276325) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt23 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92781020773 : Int) * 2291804276325 = (92781020773 : Int) * 2291804276325 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082F03LogDown = q11EdgeS002G032082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082F03LogH0 : Rat := ((14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508 : Rat) / 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625)
def q11EdgeS002G032082F03LogH1 : Rat := ((931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427 : Rat) / 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625)
def q11EdgeS002G032082F03LogH2 : Rat := ((106383762488149308262428258293641017474206115339550037107962093290060757088 : Rat) / 531296045160529134397240161620003293132876992786402037851858965691650390625)
def q11EdgeS002G032082F03LogH3 : Rat := ((101282760577945951997425804527130766366905651163629 : Rat) / 708075507427559553597742463545521101730651437109375)
def q11EdgeS002G032082F03LogH4 : Rat := ((2142722596708823897341468 : Rat) / 19258678416932375503520625)
def q11EdgeS002G032082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F03LogP1 : Rat := ((8608317815679857517529 : Rat) / 5252366840981556955505625)
def q11EdgeS002G032082F03LogP2 : Rat := ((74103135615751233385075337202410694542265841 : Rat) / 27587357432242580010301654423851471495999406640625)
def q11EdgeS002G032082F03LogP3 : Rat := ((637903342518811910777806238716241468843783824132082978629035426889 : Rat) / 144898921407417036653792771350909989036239179850836919414143354279541015625)
def q11EdgeS002G032082F03LogP4 : Rat := ((5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281 : Rat) / 761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625)
def q11EdgeS002G032082F03LogP5 : Rat := ((47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649 : Rat) / 3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625)
def q11EdgeS002G032082F03LogP6 : Rat := ((406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321 : Rat) / 20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625)
theorem q11EdgeS002G032082F03LogH6_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 6 0 = q11EdgeS002G032082F03LogH6 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082F03LogH5_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 5 1 = q11EdgeS002G032082F03LogH5 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5252366840981556955505625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH6)) = q11EdgeS002G032082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 5 0 q11EdgeS002G032082F03LogH6 q11EdgeS002G032082F03LogH5 q11EdgeS002G032082F03LogH6_exact hBridge32
theorem q11EdgeS002G032082F03LogH4_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 4 2 = q11EdgeS002G032082F03LogH4 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH4 = N3.frac (2142722596708823897341468) (19258678416932375503520625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57776035250797126510561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (1 : Int) * (57776035250797126510561875 : Int) = (8608317815679857517529 : Int) * 5252366840981556955505625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH5) = N3.frac (8608317815679857517529) (57776035250797126510561875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57776035250797126510561875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19258678416932375503520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57776035250797126510561875 + (8608317815679857517529 : Int) * 9) * (19258678416932375503520625 : Int) = (2142722596708823897341468 : Int) * 9 * 57776035250797126510561875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH5)) = N3.frac (2142722596708823897341468) (19258678416932375503520625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19258678416932375503520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19258678416932375503520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2142722596708823897341468 : Int) * 19258678416932375503520625 = (2142722596708823897341468 : Int) * 19258678416932375503520625 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH5)) = q11EdgeS002G032082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 4 1 q11EdgeS002G032082F03LogH5 q11EdgeS002G032082F03LogH4 q11EdgeS002G032082F03LogH5_exact hBridge32
theorem q11EdgeS002G032082F03LogH3_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 3 3 = q11EdgeS002G032082F03LogH3 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH3 = N3.frac (101282760577945951997425804527130766366905651163629) (708075507427559553597742463545521101730651437109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH4 = N3.frac (2142722596708823897341468) (19258678416932375503520625) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19258678416932375503520625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101153643918222793371106066220788728818664491015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (2142722596708823897341468 : Int) * (101153643918222793371106066220788728818664491015625 : Int) = (18445237103308375188534043763148221177308592572 : Int) * 5252366840981556955505625 * 19258678416932375503520625 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH4) = N3.frac (18445237103308375188534043763148221177308592572) (101153643918222793371106066220788728818664491015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101153643918222793371106066220788728818664491015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (708075507427559553597742463545521101730651437109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101153643918222793371106066220788728818664491015625 + (18445237103308375188534043763148221177308592572 : Int) * 7) * (708075507427559553597742463545521101730651437109375 : Int) = (101282760577945951997425804527130766366905651163629 : Int) * 7 * 101153643918222793371106066220788728818664491015625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH4)) = N3.frac (101282760577945951997425804527130766366905651163629) (708075507427559553597742463545521101730651437109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (708075507427559553597742463545521101730651437109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (708075507427559553597742463545521101730651437109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101282760577945951997425804527130766366905651163629 : Int) * 708075507427559553597742463545521101730651437109375 = (101282760577945951997425804527130766366905651163629 : Int) * 708075507427559553597742463545521101730651437109375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH4)) = q11EdgeS002G032082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 3 2 q11EdgeS002G032082F03LogH4 q11EdgeS002G032082F03LogH3 q11EdgeS002G032082F03LogH4_exact hBridge32
theorem q11EdgeS002G032082F03LogH2_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 2 4 = q11EdgeS002G032082F03LogH2 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH2 = N3.frac (106383762488149308262428258293641017474206115339550037107962093290060757088) (531296045160529134397240161620003293132876992786402037851858965691650390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH3 = N3.frac (101282760577945951997425804527130766366905651163629) (708075507427559553597742463545521101730651437109375) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (708075507427559553597742463545521101730651437109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (101282760577945951997425804527130766366905651163629 : Int) * (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) = (124553456043481382980225969640358847630716782269629537590300151730678963 : Int) * 5252366840981556955505625 * 708075507427559553597742463545521101730651437109375 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH3) = N3.frac (124553456043481382980225969640358847630716782269629537590300151730678963) (531296045160529134397240161620003293132876992786402037851858965691650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 531296045160529134397240161620003293132876992786402037851858965691650390625 + (124553456043481382980225969640358847630716782269629537590300151730678963 : Int) * 5) * (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) = (106383762488149308262428258293641017474206115339550037107962093290060757088 : Int) * 5 * 531296045160529134397240161620003293132876992786402037851858965691650390625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH3)) = N3.frac (106383762488149308262428258293641017474206115339550037107962093290060757088) (531296045160529134397240161620003293132876992786402037851858965691650390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106383762488149308262428258293641017474206115339550037107962093290060757088 : Int) * 531296045160529134397240161620003293132876992786402037851858965691650390625 = (106383762488149308262428258293641017474206115339550037107962093290060757088 : Int) * 531296045160529134397240161620003293132876992786402037851858965691650390625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH3)) = q11EdgeS002G032082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 2 3 q11EdgeS002G032082F03LogH3 q11EdgeS002G032082F03LogH2 q11EdgeS002G032082F03LogH3_exact hBridge32
theorem q11EdgeS002G032082F03LogH1_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 1 5 = q11EdgeS002G032082F03LogH1 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH1 = N3.frac (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427) (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH2 = N3.frac (106383762488149308262428258293641017474206115339550037107962093290060757088) (531296045160529134397240161620003293132876992786402037851858965691650390625) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (531296045160529134397240161620003293132876992786402037851858965691650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (106383762488149308262428258293641017474206115339550037107962093290060757088 : Int) * (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) = (915785237925790217365975812025364516082908793326096837885198301153620916977432937163429970995552 : Int) * 5252366840981556955505625 * 531296045160529134397240161620003293132876992786402037851858965691650390625 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH2) = N3.frac (915785237925790217365975812025364516082908793326096837885198301153620916977432937163429970995552) (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 + (915785237925790217365975812025364516082908793326096837885198301153620916977432937163429970995552 : Int) * 3) * (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) = (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427 : Int) * 3 * 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH2)) = N3.frac (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427) (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427 : Int) * 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 = (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427 : Int) * 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH2)) = q11EdgeS002G032082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 1 4 q11EdgeS002G032082F03LogH2 q11EdgeS002G032082F03LogH1 q11EdgeS002G032082F03LogH2_exact hBridge32
theorem q11EdgeS002G032082F03LogH0_exact : hsum (q11EdgeS002G032082F03LogY ^ 2) 0 6 = q11EdgeS002G032082F03LogH0 := by
  have hBridge1 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt2 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge6 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge8 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F03LogH0 = N3.frac (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508) (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F03LogH1 = N3.frac (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427) (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625) := rfl
  have hInt19 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8608317815679857517529 : Int) * (931103028686526800524671188675751809371071471102262957851491045938757665728440396561922188515917427 : Int) * (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) = (8015230790075702101078033724628530488179564692364614596018003050886678474801043901878115815504789123525956379622169077883 : Int) * 5252366840981556955505625 * 2790561730345803030921915638591179334564965686926810583040817542912812134434388890874276275634765625 := rfl
  have hBridge23 : ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH1) = N3.frac (8015230790075702101078033724628530488179564692364614596018003050886678474801043901878115815504789123525956379622169077883) (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 + (8015230790075702101078033724628530488179564692364614596018003050886678474801043901878115815504789123525956379622169077883 : Int) * 1) * (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) = (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508 : Int) * 1 * 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH1)) = N3.frac (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508) (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508 : Int) * 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 = (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508 : Int) * 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F03LogY ^ 2) * q11EdgeS002G032082F03LogH1)) = q11EdgeS002G032082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 0 5 q11EdgeS002G032082F03LogH1 q11EdgeS002G032082F03LogH0 q11EdgeS002G032082F03LogH1_exact hBridge32
theorem q11EdgeS002G032082F03LogP0_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F03LogP0 := by
  have hBridge1 : q11EdgeS002G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082F03LogP1_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F03LogP1 := by
  have hBridge1 : q11EdgeS002G032082F03LogP1 = N3.frac (8608317815679857517529) (5252366840981556955505625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8608317815679857517529 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 1 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP0 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8608317815679857517529 : Int) * 5252366840981556955505625 = (8608317815679857517529 : Int) * 5252366840981556955505625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP0 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 0 q11EdgeS002G032082F03LogP0 q11EdgeS002G032082F03LogP1 q11EdgeS002G032082F03LogP0_exact hBridge19
theorem q11EdgeS002G032082F03LogP2_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F03LogP2 := by
  have hBridge1 : q11EdgeS002G032082F03LogP2 = N3.frac (74103135615751233385075337202410694542265841) (27587357432242580010301654423851471495999406640625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP1 = N3.frac (8608317815679857517529) (5252366840981556955505625) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27587357432242580010301654423851471495999406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8608317815679857517529 : Int) * (8608317815679857517529 : Int) * (27587357432242580010301654423851471495999406640625 : Int) = (74103135615751233385075337202410694542265841 : Int) * 5252366840981556955505625 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP1 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (74103135615751233385075337202410694542265841) (27587357432242580010301654423851471495999406640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27587357432242580010301654423851471495999406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27587357432242580010301654423851471495999406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74103135615751233385075337202410694542265841 : Int) * 27587357432242580010301654423851471495999406640625 = (74103135615751233385075337202410694542265841 : Int) * 27587357432242580010301654423851471495999406640625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP1 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 1 q11EdgeS002G032082F03LogP1 q11EdgeS002G032082F03LogP2 q11EdgeS002G032082F03LogP1_exact hBridge19
theorem q11EdgeS002G032082F03LogP3_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F03LogP3 := by
  have hBridge1 : q11EdgeS002G032082F03LogP3 = N3.frac (637903342518811910777806238716241468843783824132082978629035426889) (144898921407417036653792771350909989036239179850836919414143354279541015625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP2 = N3.frac (74103135615751233385075337202410694542265841) (27587357432242580010301654423851471495999406640625) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (27587357432242580010301654423851471495999406640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144898921407417036653792771350909989036239179850836919414143354279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74103135615751233385075337202410694542265841 : Int) * (8608317815679857517529 : Int) * (144898921407417036653792771350909989036239179850836919414143354279541015625 : Int) = (637903342518811910777806238716241468843783824132082978629035426889 : Int) * 27587357432242580010301654423851471495999406640625 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP2 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (637903342518811910777806238716241468843783824132082978629035426889) (144898921407417036653792771350909989036239179850836919414143354279541015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144898921407417036653792771350909989036239179850836919414143354279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144898921407417036653792771350909989036239179850836919414143354279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (637903342518811910777806238716241468843783824132082978629035426889 : Int) * 144898921407417036653792771350909989036239179850836919414143354279541015625 = (637903342518811910777806238716241468843783824132082978629035426889 : Int) * 144898921407417036653792771350909989036239179850836919414143354279541015625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP2 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 2 q11EdgeS002G032082F03LogP2 q11EdgeS002G032082F03LogP3 q11EdgeS002G032082F03LogP2_exact hBridge19
theorem q11EdgeS002G032082F03LogP4_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F03LogP4 := by
  have hBridge1 : q11EdgeS002G032082F03LogP4 = N3.frac (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281) (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP3 = N3.frac (637903342518811910777806238716241468843783824132082978629035426889) (144898921407417036653792771350909989036239179850836919414143354279541015625) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (144898921407417036653792771350909989036239179850836919414143354279541015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (637903342518811910777806238716241468843783824132082978629035426889 : Int) * (8608317815679857517529 : Int) * (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 : Int) = (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281 : Int) * 144898921407417036653792771350909989036239179850836919414143354279541015625 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP3 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281) (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281 : Int) * 761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 = (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281 : Int) * 761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP3 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 3 q11EdgeS002G032082F03LogP3 q11EdgeS002G032082F03LogP4 q11EdgeS002G032082F03LogP3_exact hBridge19
theorem q11EdgeS002G032082F03LogP5_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F03LogP5 := by
  have hBridge1 : q11EdgeS002G032082F03LogP5 = N3.frac (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649) (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP4 = N3.frac (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281) (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5491274708086418927051070811003040555051904438146496286568154198409280712659550315437281 : Int) * (8608317815679857517529 : Int) * (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 : Int) = (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649 : Int) * 761062290094309917524158810524867091244990641889130159011132057158039673027560606602075347900390625 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP4 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649) (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649 : Int) * 3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 = (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649 : Int) * 3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP4 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 4 q11EdgeS002G032082F03LogP4 q11EdgeS002G032082F03LogP5 q11EdgeS002G032082F03LogP4_exact hBridge19
theorem q11EdgeS002G032082F03LogP6_exact : (q11EdgeS002G032082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F03LogP6 := by
  have hBridge1 : q11EdgeS002G032082F03LogP6 = N3.frac (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321) (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625) := rfl
  have hBridge2 : q11EdgeS002G032082F03LogP5 = N3.frac (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649) (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625) := rfl
  have hBridge3 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hInt4 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge8 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge10 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge9.trans hBridge8
  have hInt11 : (3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47270637900412529000396335190928432775390517114802547574558001493249098120321315516290837388247673746757598649 : Int) * (8608317815679857517529 : Int) * (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 : Int) = (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321 : Int) * 3997378336412839867902136261194904818505806456002558300100935647660696247791336757833687462262321648675722412967681884765625 * 5252366840981556955505625 := rfl
  have hBridge15 : (q11EdgeS002G032082F03LogP5 * (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321) (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321 : Int) * 20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 = (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321 : Int) * 20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 := rfl
  have hBridge19 : (q11EdgeS002G032082F03LogP5 * (q11EdgeS002G032082F03LogY ^ 2)) = q11EdgeS002G032082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03LogY ^ 2) 5 q11EdgeS002G032082F03LogP5 q11EdgeS002G032082F03LogP6 q11EdgeS002G032082F03LogP5_exact hBridge19
def q11EdgeS002G032082F03LogPositive : QI := ⟨((974922624193 : Rat) / 274877906944), ((1949845248387 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082F03LogPositive_exact : logPos q11EdgeS002G032082F03LogArgument q11EdgeS002G032082F03LogK = q11EdgeS002G032082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082F03LogArgument q11EdgeS002G032082F03LogK q11EdgeS002G032082F03LogDown q11EdgeS002G032082F03LogUp q11EdgeS002G032082F03LogY q11EdgeS002G032082F03LogH0 q11EdgeS002G032082F03LogP6 q11EdgeS002G032082F03LogPositive
    q11EdgeS002G032082F03LogDown_exact q11EdgeS002G032082F03LogUp_exact q11EdgeS002G032082F03LogY_exact q11EdgeS002G032082F03LogH0_exact q11EdgeS002G032082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03LogDown = N3.frac (1192292648549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082F03LogUp = N3.frac (596146324275) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082F03LogY = N3.frac (92781020773) (2291804276325) := rfl
  have hBridge7 : q11EdgeS002G032082F03LogH0 = N3.frac (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508) (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625) := rfl
  have hBridge8 : q11EdgeS002G032082F03LogP6 = N3.frac (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321) (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192292648549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192292648548 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291804276325 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291804276324 rfl
  have hInt15 : (0 : Int) * 2291804276325 ≤ (92781020773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92781020773 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G032082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92781020773 : Int) * (14665069130970488551075577658105946198342803236701745048299448711140106253709702489292065477444017500934508137261122413218508 : Int) * (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) = (1360640083678053955907301842189702486063264005279476243331621039192738274838867114970656937126809550698780146395761733946122280536066684 : Int) * 2291804276325 * 14657053900180412848974499624381317667854623672009380433703430708089219575234901445390187361628512711810982180881500244140625 := rfl
  have hBridge21 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0) = N3.frac (1360640083678053955907301842189702486063264005279476243331621039192738274838867114970656937126809550698780146395761733946122280536066684) (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1360640083678053955907301842189702486063264005279476243331621039192738274838867114970656937126809550698780146395761733946122280536066684 : Int) * (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) = (2721280167356107911814603684379404972126528010558952486663242078385476549677734229941313874253619101397560292791523467892244561072133368 : Int) * 1 * 33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) = N3.frac (2721280167356107911814603684379404972126528010558952486663242078385476549677734229941313874253619101397560292791523467892244561072133368) (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48118029143116006105448872095547191884143439576159161843400818653022537002558102969705576256551946307085276806244631715975441835480164639858861267566680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92781020773 : Int) * (406920674396672667778302636975998826550438068608796727102649932498176736516468800783622127925249559211263916369686359165426464218321 : Int) * (48118029143116006105448872095547191884143439576159161843400818653022537002558102969705576256551946307085276806244631715975441835480164639858861267566680908203125 : Int) = (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 2291804276325 * 20995697425032819182292688008451062110417689259199816954247134035320308670668961895129199785398670918978034386727346580921142411150991916656494140625 := rfl
  have hBridge31 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) = N3.frac (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133) (48118029143116006105448872095547191884143439576159161843400818653022537002558102969705576256551946307085276806244631715975441835480164639858861267566680908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291804276325 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92781020773 : Int) * (92781020773 : Int) * (5252366840981556955505625 : Int) = (8608317815679857517529 : Int) * 2291804276325 * 2291804276325 := rfl
  have hBridge36 : (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) = N3.frac (8608317815679857517529) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G032082F03LogY ^ 2) = (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogY) := pow_two q11EdgeS002G032082F03LogY
  have hBridge38 : (q11EdgeS002G032082F03LogY ^ 2) = N3.frac (8608317815679857517529) (5252366840981556955505625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5252366840981556955505625 - (8608317815679857517529 : Int) * 1) * (5252366840981556955505625 : Int) = (5243758523165877097988096 : Int) * 1 * 5252366840981556955505625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2)) = N3.frac (5243758523165877097988096) (5252366840981556955505625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48118029143116006105448872095547191884143439576159161843400818653022537002558102969705576256551946307085276806244631715975441835480164639858861267566680908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5252366840981556955505625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48039166546486963345449964661901070581955108763223385479295236785230388678786066261680565164120863425332297426434895410974368976850156257280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5243758523165877097988096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 5252366840981556955505625 * (48039166546486963345449964661901070581955108763223385479295236785230388678786066261680565164120863425332297426434895410974368976850156257280000000000000000000000 : Int) = (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 48118029143116006105448872095547191884143439576159161843400818653022537002558102969705576256551946307085276806244631715975441835480164639858861267566680908203125 * (5243758523165877097988096 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))) = N3.frac (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133) (48039166546486963345449964661901070581955108763223385479295236785230388678786066261680565164120863425332297426434895410974368976850156257280000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48039166546486963345449964661901070581955108763223385479295236785230388678786066261680565164120863425332297426434895410974368976850156257280000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * (24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 : Int) = (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 1 * 48039166546486963345449964661901070581955108763223385479295236785230388678786066261680565164120863425332297426434895410974368976850156257280000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2)))) = N3.frac (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133) (24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G032082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G032082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G032082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G032082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596146324275 : Int) * 1099511627776 - (1192292648549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192292648549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192292648549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192292648549 : Int) = (1 : Int) * 1099511627776 * (1192292648549 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) / q11EdgeS002G032082F03LogDown) = N3.frac (1) (1192292648549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2721280167356107911814603684379404972126528010558952486663242078385476549677734229941313874253619101397560292791523467892244561072133368 : Int) * 24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 - (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125) * (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Int) = (21404604107243782528189056803789802735869399993417436706869184395203496072133995474870932312590963217838169151999539727886508782181543953622864234262904092577529 : Int) * 33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 * 24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) = N3.frac (21404604107243782528189056803789802735869399993417436706869184395203496072133995474870932312590963217838169151999539727886508782181543953622864234262904092577529) (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G032082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21404604107243782528189056803789802735869399993417436706869184395203496072133995474870932312590963217838169151999539727886508782181543953622864234262904092577529 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000) * (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Int) = (937105457431288579484098844940120009686353365311062078883839019179449504796760440941025178594535024093854215644280706298397102186080850382143869697267731209735929 : Int) * 264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogK : Rat) * L2.lo)) = N3.frac (937105457431288579484098844940120009686353365311062078883839019179449504796760440941025178594535024093854215644280706298397102186080850382143869697267731209735929) (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2721280167356107911814603684379404972126528010558952486663242078385476549677734229941313874253619101397560292791523467892244561072133368 : Int) * 24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 + (37754515544160856031220024719950825028599818375842768347845375490460383575359839462111643329215042744389370920281204837222171720043981908182133 : Int) * 33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125) * (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) = (4280920821448756671757679755065727084541988766467117467213037732748879944946451252999874194101486276858864478946096020890533805673610074502128415046101214516891 : Int) * 33591098806759489856283734630034210063627502519934672283475305653622196192155247198935154853573194648978031297242596917603015899658203125 * 24019583273243481672724982330950535290977554381611692739647618392615194339393033130840282582060431712666148713217447705487184488425078128640000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) = N3.frac (4280920821448756671757679755065727084541988766467117467213037732748879944946451252999874194101486276858864478946096020890533805673610074502128415046101214516891) (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192292648549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4280920821448756671757679755065727084541988766467117467213037732748879944946451252999874194101486276858864478946096020890533805673610074502128415046101214516891 : Int) * 1192292648549 + (1 : Int) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000) * (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) = (4280920821493077236231045248622068551780206369001867942205455628842781998017067184878786967776767304787171947160246014642327902438297033094128415046101214516891 : Int) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 * 1192292648549 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) / q11EdgeS002G032082F03LogDown)) = N3.frac (4280920821493077236231045248622068551780206369001867942205455628842781998017067184878786967776767304787171947160246014642327902438297033094128415046101214516891) (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G032082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4280920821493077236231045248622068551780206369001867942205455628842781998017067184878786967776767304787171947160246014642327902438297033094128415046101214516891 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000) * (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Int) = (187421091486302036627677218291893788240276974238171252265800175683889712363078480080428403361898902844429624354019144077583774219063550243558688537019742497363611 : Int) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) / q11EdgeS002G032082F03LogDown)) + ((q11EdgeS002G032082F03LogK : Rat) * L2.hi)) = N3.frac (187421091486302036627677218291893788240276974238171252265800175683889712363078480080428403361898902844429624354019144077583774219063550243558688537019742497363611) (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3899690496772 : Int) * 264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 ≤ (937105457431288579484098844940120009686353365311062078883839019179449504796760440941025178594535024093854215644280706298397102186080850382143869697267731209735929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44938241542876748279202820883933131483018392273644270973264020830855342003750716213174429466829400298054711059823096853102128443946887211603482095188953901563904 rfl
  have hInt114 : (937105457431288579484098844940120009686353365311062078883839019179449504796760440941025178594535024093854215644280706298397102186080850382143869697267731209735929 : Int) * 1099511627776 < ((3899690496772 : Int)+1) * 264215416005678298399974805640455888200753098197728620136123802318767137733323364439243108402664748839327635845391924760359029372675859415040000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219277174462801550120771984756522756717734705924084349162859781487911795729572648226068678935835348541272924785568827907256900928728972203436517904811046098436095 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogK : Rat) * L2.lo))) = N3.frac (3899690496772) 1099511627776 := root129_rdn_cert (3899690496772 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3899690496774 : Int)-1) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 < (187421091486302036627677218291893788240276974238171252265800175683889712363078480080428403361898902844429624354019144077583774219063550243558688537019742497363611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4875724036735766289112397012422817019856364442191071919817929954630302403889183285296501184720089918986214288977178174943187776365534793185109124627319159259135 rfl
  have hInt118 : (187421091486302036627677218291893788240276974238171252265800175683889712363078480080428403361898902844429624354019144077583774219063550243558688537019742497363611 : Int) * 1099511627776 ≤ (3899690496774 : Int) * 52843083201135659679994961128091177640150619639545724027224760463753427546664672887848621680532949767865527169078384952071805874535171883008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47967359164399893390882564115668360620294255197354652107406830509123125142775489602552120495812859848879312880101206777128618098169637089822890875372680840740864 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) / q11EdgeS002G032082F03LogDown)) + ((q11EdgeS002G032082F03LogK : Rat) * L2.hi))) = N3.frac (3899690496774) 1099511627776 := root129_rup_cert (3899690496774 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G032082F03LogPositive.lo = N3.frac (974922624193) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G032082F03LogPositive.hi = N3.frac (1949845248387) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3899690496772 : Int) * 274877906944 = (974922624193 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogK : Rat) * L2.lo))) = q11EdgeS002G032082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3899690496774 : Int) * 549755813888 = (1949845248387 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G032082F03LogY * q11EdgeS002G032082F03LogP6) / ((1 : Rat) - (q11EdgeS002G032082F03LogY ^ 2))))) + ((q11EdgeS002G032082F03LogUp - q11EdgeS002G032082F03LogDown) / q11EdgeS002G032082F03LogDown)) + ((q11EdgeS002G032082F03LogK : Rat) * L2.hi))) = q11EdgeS002G032082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G032082F03LogValue : QI := ⟨((974922624193 : Rat) / 274877906944), ((1949845248387 : Rat) / 549755813888)⟩
theorem q11EdgeS002G032082F03LogValue_exact : logI q11EdgeS002G032082F03LogArgument = q11EdgeS002G032082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082F03LogArgument q11EdgeS002G032082F03LogK q11EdgeS002G032082F03LogPositive q11EdgeS002G032082F03LogValue q11EdgeS002G032082F03LogK_exact q11EdgeS002G032082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03LogArgument = N3.frac (880537817482007322318422745812604550477138681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (880537817482007322318422745812604550477138681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 880537817482007322318422745812604550477138680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F03LogPositive.lo = N3.frac (974922624193) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G032082F03LogPositive.hi = N3.frac (1949845248387) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G032082F03LogValue.lo = N3.frac (974922624193) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G032082F03LogValue.hi = N3.frac (1949845248387) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (974922624193 : Int) * 274877906944 = (974922624193 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G032082F03LogPositive.lo = q11EdgeS002G032082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1949845248387 : Int) * 549755813888 = (1949845248387 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G032082F03LogPositive.hi = q11EdgeS002G032082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082F03AtanMagnitude : Rat := ((29657323691059370303541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082F03AtanReduced : Rat := ((990438774350000000000 : Rat) / 29657323691059370303541)
def q11EdgeS002G032082F03AtanRatio : Rat := ((990438774350000000000 : Rat) / 29657323691059370303541)
def q11EdgeS002G032082F03AtanDown : Rat := ((9179848461 : Rat) / 274877906944)
def q11EdgeS002G032082F03AtanUp : Rat := ((36719393845 : Rat) / 1099511627776)
def q11EdgeS002G032082F03AtanIndex : Nat := 0
theorem q11EdgeS002G032082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082F03AtanArgument = q11EdgeS002G032082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082F03AtanArgument = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (29657323691059370303541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29657323691059370303541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082F03AtanMagnitude = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29657323691059370303541 : Int) * 990438774350000000000 = (29657323691059370303541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082F03AtanArgument = q11EdgeS002G032082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082F03AtanMagnitude = q11EdgeS002G032082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G032082F03AtanMagnitude = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (29657323691059370303541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28666884916709370303540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (29657323691059370303541 : Int) = (990438774350000000000 : Int) * 1 * (29657323691059370303541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082F03AtanMagnitude) = N3.frac (990438774350000000000) (29657323691059370303541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082F03AtanReduced = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hInt14 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 29657323691059370303541 = (990438774350000000000 : Int) * 29657323691059370303541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082F03AtanMagnitude) = q11EdgeS002G032082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082F03AtanIndex_exact : atIdx q11EdgeS002G032082F03AtanReduced = q11EdgeS002G032082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G032082F03AtanReduced = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29657323691059370303541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29657323691059370303540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 29657323691059370303541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21733813496259370303540 rfl
  have hBridge13 : q11EdgeS002G032082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082F03AtanIndex]
theorem q11EdgeS002G032082F03AtanRatio_exact : (q11EdgeS002G032082F03AtanReduced - (q11EdgeS002G032082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082F03AtanReduced * ((q11EdgeS002G032082F03AtanIndex : Rat) / 4)) = q11EdgeS002G032082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G032082F03AtanReduced = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 29657323691059370303541) * (29657323691059370303541 : Int) = (990438774350000000000 : Int) * 29657323691059370303541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082F03AtanReduced - ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (29657323691059370303541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29657323691059370303541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082F03AtanReduced * ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082F03AtanReduced * ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (29657323691059370303541 : Int) = (990438774350000000000 : Int) * 29657323691059370303541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F03AtanReduced - ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F03AtanReduced * ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (29657323691059370303541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082F03AtanRatio = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hInt35 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29657323691059370303541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 29657323691059370303541 = (990438774350000000000 : Int) * 29657323691059370303541 := rfl
  have hBridge38 : ((q11EdgeS002G032082F03AtanReduced - ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F03AtanReduced * ((q11EdgeS002G032082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082F03AtanDown_exact : rdn q11EdgeS002G032082F03AtanRatio = q11EdgeS002G032082F03AtanDown := by
  have hBridge1 : q11EdgeS002G032082F03AtanRatio = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hInt2 : 0 < (29657323691059370303541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (36719393844 : Int) * 29657323691059370303541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27034056583240193198396 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((36719393844 : Int)+1) * 29657323691059370303541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2623267107819177105144 rfl
  have hBridge5 : (rdn q11EdgeS002G032082F03AtanRatio) = N3.frac (36719393844) 1099511627776 := root129_rdn_cert (36719393844 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36719393844 : Int) * 274877906944 = (9179848461 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082F03AtanRatio) = q11EdgeS002G032082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082F03AtanUp_exact : rup q11EdgeS002G032082F03AtanRatio = q11EdgeS002G032082F03AtanUp := by
  have hBridge1 : q11EdgeS002G032082F03AtanRatio = N3.frac (990438774350000000000) (29657323691059370303541) := rfl
  have hInt2 : 0 < (29657323691059370303541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((36719393845 : Int)-1) * 29657323691059370303541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27034056583240193198395 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (36719393845 : Int) * 29657323691059370303541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2623267107819177105145 rfl
  have hBridge5 : (rup q11EdgeS002G032082F03AtanRatio) = N3.frac (36719393845) 1099511627776 := root129_rup_cert (36719393845 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F03AtanUp = N3.frac (36719393845) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36719393845 : Int) * 1099511627776 = (36719393845 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082F03AtanRatio) = q11EdgeS002G032082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082F03AtanH0 : Rat := ((135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451 : Rat) / (55 * 2 ^ 380))
def q11EdgeS002G032082F03AtanH1 : Rat := ((1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247 : Rat) / (165 * 2 ^ 304))
def q11EdgeS002G032082F03AtanH2 : Rat := ((4741173861450707144628809944926969456860999276430952317166528891937891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G032082F03AtanH3 : Rat := ((62744472979002579676563465736117407116992790775 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G032082F03AtanH4 : Rat := ((830378074425155240993807 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G032082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F03AtanP1 : Rat := ((84269617766924068521 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G032082F03AtanP2 : Rat := ((7101368478583484632865379790803503127441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G032082F03AtanP3 : Rat := ((598429607312313358198981057125150390058629738253399279384761 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G032082F03AtanP4 : Rat := ((50429434268619115242795676044610509844671188605178636809448088910587467887208481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G032082F03AtanP5 : Rat := ((4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G032082F03AtanP6 : Rat := ((358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G032082F03AtanH6_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 6 0 = q11EdgeS002G032082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082F03AtanH5_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 5 1 = q11EdgeS002G032082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84269617766924068521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH6)) = q11EdgeS002G032082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 5 0 q11EdgeS002G032082F03AtanH6 q11EdgeS002G032082F03AtanH5 q11EdgeS002G032082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22203e39d1ff3104 : q11EdgeS002G032082F03AtanH4 = N3.frac (830378074425155240993807) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanH4_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 4 2 = q11EdgeS002G032082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH4 = N3.frac (830378074425155240993807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_22203e39d1ff3104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84269617766924068521 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-84269617766924068521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH5) = N3.frac (-84269617766924068521) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-84269617766924068521 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830378074425155240993807 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH5)) = N3.frac (830378074425155240993807) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830378074425155240993807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830378074425155240993807 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH5)) = q11EdgeS002G032082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 4 1 q11EdgeS002G032082F03AtanH5 q11EdgeS002G032082F03AtanH4 q11EdgeS002G032082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c38fb24a76e85a3 : q11EdgeS002G032082F03AtanH3 = N3.frac (62744472979002579676563465736117407116992790775) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanH3_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 3 3 = q11EdgeS002G032082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH3 = N3.frac (62744472979002579676563465736117407116992790775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9c38fb24a76e85a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH4 = N3.frac (830378074425155240993807) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_22203e39d1ff3104
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84269617766924068521 : Int) * (830378074425155240993807 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-7775071437093584285873845665768411978294383 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH4) = N3.frac (-7775071437093584285873845665768411978294383) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-7775071437093584285873845665768411978294383 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62744472979002579676563465736117407116992790775 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH4)) = N3.frac (62744472979002579676563465736117407116992790775) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62744472979002579676563465736117407116992790775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62744472979002579676563465736117407116992790775 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH4)) = q11EdgeS002G032082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 3 2 q11EdgeS002G032082F03AtanH4 q11EdgeS002G032082F03AtanH3 q11EdgeS002G032082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7d3d992aa9ead927 : q11EdgeS002G032082F03AtanH2 = N3.frac (4741173861450707144628809944926969456860999276430952317166528891937891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanH2_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 2 4 = q11EdgeS002G032082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH2 = N3.frac (4741173861450707144628809944926969456860999276430952317166528891937891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d3d992aa9ead927
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH3 = N3.frac (62744472979002579676563465736117407116992790775) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_9c38fb24a76e85a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84269617766924068521 : Int) * (62744472979002579676563465736117407116992790775 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-755350393561091846516942077697108339827628387237687901541302384825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH3) = N3.frac (-755350393561091846516942077697108339827628387237687901541302384825) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-755350393561091846516942077697108339827628387237687901541302384825 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4741173861450707144628809944926969456860999276430952317166528891937891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH3)) = N3.frac (4741173861450707144628809944926969456860999276430952317166528891937891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4741173861450707144628809944926969456860999276430952317166528891937891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4741173861450707144628809944926969456860999276430952317166528891937891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH3)) = q11EdgeS002G032082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 2 3 q11EdgeS002G032082F03AtanH3 q11EdgeS002G032082F03AtanH2 q11EdgeS002G032082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_253d14d6b691aca9 : q11EdgeS002G032082F03AtanH1 = N3.frac (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanH1_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 1 5 = q11EdgeS002G032082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH1 = N3.frac (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_253d14d6b691aca9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH2 = N3.frac (4741173861450707144628809944926969456860999276430952317166528891937891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7d3d992aa9ead927
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-84269617766924068521 : Int) * (4741173861450707144628809944926969456860999276430952317166528891937891 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-399536909070982502846229707875996504414231791336652641362949010158947190846048321760229211 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH2) = N3.frac (-399536909070982502846229707875996504414231791336652641362949010158947190846048321760229211) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-399536909070982502846229707875996504414231791336652641362949010158947190846048321760229211 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH2)) = N3.frac (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH2)) = q11EdgeS002G032082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 1 4 q11EdgeS002G032082F03AtanH2 q11EdgeS002G032082F03AtanH1 q11EdgeS002G032082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d450576de89272aa : q11EdgeS002G032082F03AtanH0 = N3.frac (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanH0_exact : hsum (-q11EdgeS002G032082F03AtanDown ^ 2) 0 6 = q11EdgeS002G032082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge8 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (-84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F03AtanH0 = N3.frac (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d450576de89272aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F03AtanH1 = N3.frac (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_253d14d6b691aca9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-84269617766924068521 : Int) * (1791393048447134808407693516676624792212049491052013942635714748401378702219198156476109003247 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-50320002487654980029066066984369477859895080579146457687329856562011935517586037908324719024278915834889079829229 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH1) = N3.frac (-50320002487654980029066066984369477859895080579146457687329856562011935517586037908324719024278915834889079829229) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-50320002487654980029066066984369477859895080579146457687329856562011935517586037908324719024278915834889079829229 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH1)) = N3.frac (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F03AtanDown ^ 2)) * q11EdgeS002G032082F03AtanH1)) = q11EdgeS002G032082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F03AtanDown ^ 2) 0 5 q11EdgeS002G032082F03AtanH1 q11EdgeS002G032082F03AtanH0 q11EdgeS002G032082F03AtanH1_exact hBridge33
theorem q11EdgeS002G032082F03AtanP0_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fe3431cc07d19dae : q11EdgeS002G032082F03AtanP1 = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP1_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP1 = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe3431cc07d19dae
  have hBridge2 : q11EdgeS002G032082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP0 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84269617766924068521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (84269617766924068521 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP0 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 0 q11EdgeS002G032082F03AtanP0 q11EdgeS002G032082F03AtanP1 q11EdgeS002G032082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_654073fd4ce8bc67 : q11EdgeS002G032082F03AtanP2 = N3.frac (7101368478583484632865379790803503127441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP2_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP2 = N3.frac (7101368478583484632865379790803503127441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_654073fd4ce8bc67
  have hBridge2 : q11EdgeS002G032082F03AtanP1 = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fe3431cc07d19dae
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84269617766924068521 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (7101368478583484632865379790803503127441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP1 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (7101368478583484632865379790803503127441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7101368478583484632865379790803503127441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (7101368478583484632865379790803503127441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP1 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 1 q11EdgeS002G032082F03AtanP1 q11EdgeS002G032082F03AtanP2 q11EdgeS002G032082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_23e9705b98349d15 : q11EdgeS002G032082F03AtanP3 = N3.frac (598429607312313358198981057125150390058629738253399279384761) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP3_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP3 = N3.frac (598429607312313358198981057125150390058629738253399279384761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23e9705b98349d15
  have hBridge2 : q11EdgeS002G032082F03AtanP2 = N3.frac (7101368478583484632865379790803503127441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_654073fd4ce8bc67
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7101368478583484632865379790803503127441 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (598429607312313358198981057125150390058629738253399279384761 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP2 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (598429607312313358198981057125150390058629738253399279384761) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (598429607312313358198981057125150390058629738253399279384761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (598429607312313358198981057125150390058629738253399279384761 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP2 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 2 q11EdgeS002G032082F03AtanP2 q11EdgeS002G032082F03AtanP3 q11EdgeS002G032082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43b0d6feee4f39ef : q11EdgeS002G032082F03AtanP4 = N3.frac (50429434268619115242795676044610509844671188605178636809448088910587467887208481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP4_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP4 = N3.frac (50429434268619115242795676044610509844671188605178636809448088910587467887208481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_43b0d6feee4f39ef
  have hBridge2 : q11EdgeS002G032082F03AtanP3 = N3.frac (598429607312313358198981057125150390058629738253399279384761) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_23e9705b98349d15
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (598429607312313358198981057125150390058629738253399279384761 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (50429434268619115242795676044610509844671188605178636809448088910587467887208481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP3 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (50429434268619115242795676044610509844671188605178636809448088910587467887208481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50429434268619115242795676044610509844671188605178636809448088910587467887208481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (50429434268619115242795676044610509844671188605178636809448088910587467887208481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP3 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 3 q11EdgeS002G032082F03AtanP3 q11EdgeS002G032082F03AtanP4 q11EdgeS002G032082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_297f5ce3bf1a8f5f : q11EdgeS002G032082F03AtanP5 = N3.frac (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP5_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP5 = N3.frac (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_297f5ce3bf1a8f5f
  have hBridge2 : q11EdgeS002G032082F03AtanP4 = N3.frac (50429434268619115242795676044610509844671188605178636809448088910587467887208481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_43b0d6feee4f39ef
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50429434268619115242795676044610509844671188605178636809448088910587467887208481 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP4 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP4 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 4 q11EdgeS002G032082F03AtanP4 q11EdgeS002G032082F03AtanP5 q11EdgeS002G032082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c4d33a488533272 : q11EdgeS002G032082F03AtanP6 = N3.frac (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanP6_exact : (q11EdgeS002G032082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G032082F03AtanP6 = N3.frac (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7c4d33a488533272
  have hBridge2 : q11EdgeS002G032082F03AtanP5 = N3.frac (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_297f5ce3bf1a8f5f
  have hBridge3 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9179848461 : Int) * (9179848461 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (84269617766924068521 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F03AtanDown ^ 2) = (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanDown) := pow_two q11EdgeS002G032082F03AtanDown
  have hBridge10 : (q11EdgeS002G032082F03AtanDown ^ 2) = N3.frac (84269617766924068521) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4249669150018754862890965488051629185224559459564519657066827705771692123710741357315141181856326601 : Int) * (84269617766924068521 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F03AtanP5 * (q11EdgeS002G032082F03AtanDown ^ 2)) = N3.frac (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F03AtanP5 * (q11EdgeS002G032082F03AtanDown ^ 2)) = q11EdgeS002G032082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F03AtanDown ^ 2) 5 q11EdgeS002G032082F03AtanP5 q11EdgeS002G032082F03AtanP6 q11EdgeS002G032082F03AtanP5_exact hBridge19
def q11EdgeS002G032082F03AtanSeries : QI := ⟨((1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Rat) / (715 * 2 ^ 494)), ((1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS002G032082F03AtanShifted : QI := ⟨((1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Rat) / (715 * 2 ^ 494)), ((1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS002G032082F03AtanPositive : QI := ⟨((1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Rat) / (13637542724609375 * 2 ^ 494)), ((1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS002G032082F03AtanValue : QI := ⟨((1690403074241 : Rat) / 1099511627776), ((1690403074243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2a0fb9f234ebdefa : q11EdgeS002G032082F03AtanSeries.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9f48a73be5763fbd : q11EdgeS002G032082F03AtanSeries.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanSeries_exact : atser q11EdgeS002G032082F03AtanRatio = q11EdgeS002G032082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082F03AtanRatio q11EdgeS002G032082F03AtanDown q11EdgeS002G032082F03AtanUp q11EdgeS002G032082F03AtanH0 q11EdgeS002G032082F03AtanP6 q11EdgeS002G032082F03AtanSeries
    q11EdgeS002G032082F03AtanDown_exact q11EdgeS002G032082F03AtanUp_exact q11EdgeS002G032082F03AtanH0_exact q11EdgeS002G032082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03AtanDown = N3.frac (9179848461) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G032082F03AtanUp = N3.frac (36719393845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082F03AtanH0 = N3.frac (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d450576de89272aa
  have hBridge7 : q11EdgeS002G032082F03AtanP6 = N3.frac (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_7c4d33a488533272
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (9179848461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9179848461 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (9179848461 : Int) * (135394076297618367312180134277259302977101708661645826463384928720532656654004075438828215532142618599437894636850451 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (1242897102929208547136049512199872159732279838498079809786977210765776407285500721404855093996115713382559932547171766499505911 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) = N3.frac (1242897102929208547136049512199872159732279838498079809786977210765776407285500721404855093996115713382559932547171766499505911) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9179848461 : Int) * (358117994907969569513272557341221643775249552686072498029091316467140378004371230433859709197225872037952161122679027121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) = N3.frac (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat)) = N3.frac (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1242897102929208547136049512199872159732279838498079809786977210765776407285500721404855093996115713382559932547171766499505911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) - ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat))) = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1242897102929208547136049512199872159732279838498079809786977210765776407285500721404855093996115713382559932547171766499505911 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3287468924412330289331247604582347758470114836116181037166779454699342556094385490970943413764061466896978079873649099313689110781 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1220838449069965019700950093289274580347626877777877817886825794596280221574641562316646347838553561748670993431920028618463816183243093103055013760603 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) + ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat))) = N3.frac (1220838449069965019700950093289274580347626877777877817886825794596280221574641562316646347838553561748670993431920028618463816183243093103055013760603) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((36719393845 : Int) * 274877906944 - (9179848461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G032082F03AtanUp - q11EdgeS002G032082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((1220838449069965019700950093289274580347626877777877817886825794596280221574641562316646347838553561748670993431920028618463816183243093103055013760603 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) + ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F03AtanUp - q11EdgeS002G032082F03AtanDown)) = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082F03AtanSeries.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0fb9f234ebdefa
  have hBridge52 : q11EdgeS002G032082F03AtanSeries.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f48a73be5763fbd
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) - ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat))) = q11EdgeS002G032082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanH0) + ((q11EdgeS002G032082F03AtanDown * q11EdgeS002G032082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F03AtanUp - q11EdgeS002G032082F03AtanDown)) = q11EdgeS002G032082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3da7fbebd42e46e3 : q11EdgeS002G032082F03AtanShifted.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ea4dbf01c07f21b : q11EdgeS002G032082F03AtanShifted.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanShifted_exact : atanS q11EdgeS002G032082F03AtanReduced = q11EdgeS002G032082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082F03AtanReduced q11EdgeS002G032082F03AtanRatio q11EdgeS002G032082F03AtanIndex q11EdgeS002G032082F03AtanSeries q11EdgeS002G032082F03AtanShifted
    q11EdgeS002G032082F03AtanIndex_exact q11EdgeS002G032082F03AtanRatio_exact q11EdgeS002G032082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03AtanSeries.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2a0fb9f234ebdefa
  have hBridge5 : q11EdgeS002G032082F03AtanSeries.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9f48a73be5763fbd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082F03AtanSeries.lo) = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082F03AtanSeries.hi) = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082F03AtanShifted.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3da7fbebd42e46e3
  have hBridge17 : q11EdgeS002G032082F03AtanShifted.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ea4dbf01c07f21b
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082F03AtanSeries.lo) = q11EdgeS002G032082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082F03AtanSeries.hi) = q11EdgeS002G032082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d19687fa8aec639 : q11EdgeS002G032082F03AtanPositive.lo = N3.frac (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_021627659716cc2c : q11EdgeS002G032082F03AtanPositive.hi = N3.frac (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G032082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F03AtanPositive_exact : atanP q11EdgeS002G032082F03AtanMagnitude = q11EdgeS002G032082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082F03AtanMagnitude q11EdgeS002G032082F03AtanReduced q11EdgeS002G032082F03AtanShifted q11EdgeS002G032082F03AtanPositive
    q11EdgeS002G032082F03AtanReduced_exact q11EdgeS002G032082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03AtanMagnitude = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (29657323691059370303541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28666884916709370303540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082F03AtanShifted.lo = N3.frac (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3da7fbebd42e46e3
  have hBridge24 : q11EdgeS002G032082F03AtanShifted.hi = N3.frac (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5ea4dbf01c07f21b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1220838449103225159724717064600811637796581965269900446551877469034761213089147616140715436809960064229332814191980521607166556485481636473580420419163 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F03AtanShifted.hi) = N3.frac (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1220838449069965019339328511603918248521189641273819564455113162623500307486295822299718666668171157741867217917873267259796227397141692178549211574693 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F03AtanShifted.lo) = N3.frac (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082F03AtanPositive.lo = N3.frac (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d19687fa8aec639
  have hBridge46 : q11EdgeS002G032082F03AtanPositive.hi = N3.frac (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_021627659716cc2c
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F03AtanShifted.hi) = q11EdgeS002G032082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F03AtanShifted.lo) = q11EdgeS002G032082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082F03AtanValue_exact : atanI q11EdgeS002G032082F03AtanArgument = q11EdgeS002G032082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082F03AtanArgument q11EdgeS002G032082F03AtanMagnitude q11EdgeS002G032082F03AtanPositive q11EdgeS002G032082F03AtanValue
    q11EdgeS002G032082F03AtanMagnitude_exact q11EdgeS002G032082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03AtanArgument = N3.frac (29657323691059370303541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (29657323691059370303541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29657323691059370303541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F03AtanPositive.lo = N3.frac (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d19687fa8aec639
  have hBridge10 : q11EdgeS002G032082F03AtanPositive.hi = N3.frac (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_021627659716cc2c
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1690403074241 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 550954549022347204923966971986844386904998072723187409353351993121058177762741915190340124569843532568943459836559909103127902886252342000101046680815634576127819776 rfl
  have hInt13 : (1072369440953981145297343896845898514918384616598964811215233487324005149331696323637956167193542939026649501367014861679182150055718133354043021394412121249734642001 : Int) * 1099511627776 < ((1690403074241 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 146561142688882309275358659045066209535704324778517082166740890045235820129799465555290770333405454737080370085879383200073754179588634248023164519184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS002G032082F03AtanPositive.lo) = N3.frac (1690403074241) 1099511627776 := root129_rdn_cert (1690403074241 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1690403074243 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 550954560440734505633633762489780570481457808190516129712569923052021204346965632009672553211945096113019776924433532123964164946717873142173048885495658191867871231 rfl
  have hInt17 : (1072369440954615532133743702038556785545323633746359183268191323393149354955855087954624520158427339855996125008746592271446719146743063738422631533006516255486981807 : Int) * 1099511627776 ≤ (1690403074243 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146561131270495008565691868542130025959244589311188361807522960114272793545575748735958341691303891193004052998005760179237492119123103105951162314504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS002G032082F03AtanPositive.hi) = N3.frac (1690403074243) 1099511627776 := root129_rup_cert (1690403074243 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082F03AtanValue.lo = N3.frac (1690403074241) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082F03AtanValue.hi = N3.frac (1690403074243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1690403074241 : Int) * 1099511627776 = (1690403074241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082F03AtanPositive.lo) = q11EdgeS002G032082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1690403074243 : Int) * 1099511627776 = (1690403074243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082F03AtanPositive.hi) = q11EdgeS002G032082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082F03 : EV := ⟨⟨((5338625990769 : Rat) / 1099511627776), ((667328248847 : Rat) / 137438953472)⟩, ⟨((974922624193 : Rat) / 549755813888), ((1949845248387 : Rat) / 1099511627776)⟩, ⟨((1690403074241 : Rat) / 1099511627776), ((1690403074243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082F03AtU_exact : edge q11EdgeS002G032082F03U q11EdgeS002G032082Y = q11EdgeS002G032082F03 := by
  refine q11Edge082_exact q11EdgeS002G032082F03U q11EdgeS002G032082Y q11EdgeS002G032082F03LogArgument q11EdgeS002G032082F03AtanArgument q11EdgeS002G032082F03LogValue q11EdgeS002G032082F03AtanValue q11EdgeS002G032082F03
    q11EdgeS002G032082F03LogArgument_exact q11EdgeS002G032082F03AtanArgument_exact q11EdgeS002G032082F03LogValue_exact q11EdgeS002G032082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F03U = N3.frac (29657323691059370303541) (5037412290602236045000) := rfl
  have hBridge5 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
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
  have hInt17 : 0 < (5037412290602236045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5037412290602236044999 rfl
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (29657323691059370303541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29657323691059370303541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082F03LogValue.lo = N3.frac (974922624193) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G032082F03LogValue.hi = N3.frac (1949845248387) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (974922624193 : Int) * (549755813888 : Int) = (974922624193 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) = N3.frac (974922624193) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1949845248387 : Int) * (1099511627776 : Int) = (1949845248387 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) = N3.frac (1949845248387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082F03AtanValue.lo = N3.frac (1690403074241) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082F03AtanValue.hi = N3.frac (1690403074243) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((974922624193 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (425166810305 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) - (1 : Rat)) = N3.frac (425166810305) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (553869338741889330118333038592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29657323691059370303541 : Int) * (425166810305 : Int) * (553869338741889330118333038592000 : Int) = (2521861943182124343667673323358001 : Int) * 5037412290602236045000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) - (1 : Rat))) = N3.frac (2521861943182124343667673323358001) (553869338741889330118333038592000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1690403074241 : Int) * (8654208417842020783098953728 : Int) = (2616001170326137650809921875 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.lo) = N3.frac (2616001170326137650809921875) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (553869338741889330118333038592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (553869338741889330118333038592000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2521861943182124343667673323358001 : Int) * 8654208417842020783098953728 + (2616001170326137650809921875 : Int) * 553869338741889330118333038592000) * (553869338741889330118333038592000 : Int) = (2689286018082997153319508323358001 : Int) * 553869338741889330118333038592000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.lo)) = N3.frac (2689286018082997153319508323358001) (553869338741889330118333038592000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1949845248387 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (850333620611 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) - (1 : Rat)) = N3.frac (850333620611) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29657323691059370303541 : Int) * (850333620611 : Int) * (5538693387418893301183330385920000 : Int) = (25218619431850900760367792603883551 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) - (1 : Rat))) = N3.frac (25218619431850900760367792603883551) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1690403074243 : Int) * (8654208417842020783098953728 : Int) = (2616001170329232771979765625 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.hi) = N3.frac (2616001170329232771979765625) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5538693387418893301183330385920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((25218619431850900760367792603883551 : Int) * 8654208417842020783098953728 + (2616001170329232771979765625 : Int) * 5538693387418893301183330385920000) * (5538693387418893301183330385920000 : Int) = (26892860180861609734434842603883551 : Int) * 5538693387418893301183330385920000 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.hi)) = N3.frac (26892860180861609734434842603883551) (5538693387418893301183330385920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (553869338741889330118333038592000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5338625990769 : Int) * 553869338741889330118333038592000 ≤ (2689286018082997153319508323358001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183770149171408267413929146187776 rfl
  have hInt80 : (2689286018082997153319508323358001 : Int) * 1099511627776 < ((5338625990769 : Int)+1) * 553869338741889330118333038592000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370099189570481062704403892404223 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.lo))) = N3.frac (5338625990769) 1099511627776 := root129_rdn_cert (5338625990769 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5538693387418893301183330385920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5338625990776 : Int)-1) * 5538693387418893301183330385920000 < (26892860180861609734434842603883551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3392111312233209360034429273112575 rfl
  have hInt84 : (26892860180861609734434842603883551 : Int) * 1099511627776 ≤ (5338625990776 : Int) * 5538693387418893301183330385920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2146582075185683941148901112807424 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.hi))) = N3.frac (5338625990776) 1099511627776 := root129_rup_cert (5338625990776 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082F03.g.lo = N3.frac (5338625990769) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5338625990769 : Int) * 1099511627776 = (5338625990769 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.lo))) = q11EdgeS002G032082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082F03.g.hi = N3.frac (667328248847) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5338625990776 : Int) * 137438953472 = (667328248847 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F03AtanValue.hi))) = q11EdgeS002G032082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082F03.l.lo = N3.frac (974922624193) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (974922624193 : Int) * 549755813888 = (974922624193 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.lo) = q11EdgeS002G032082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082F03.l.hi = N3.frac (1949845248387) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1949845248387 : Int) * 1099511627776 = (1949845248387 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F03LogValue.hi) = q11EdgeS002G032082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082F03.a.lo = N3.frac (1690403074241) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1690403074241 : Int) * 1099511627776 = (1690403074241 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082F03AtanValue.lo = q11EdgeS002G032082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082F03.a.hi = N3.frac (1690403074243) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1690403074243 : Int) * 1099511627776 = (1690403074243 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082F03AtanValue.hi = q11EdgeS002G032082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082F03_exact : edge (q11EdgeS002G032082X + frequencyEdge 3) q11EdgeS002G032082Y = q11EdgeS002G032082F03 := by
  rw [q11EdgeS002G032082F03U_exact]
  exact q11EdgeS002G032082F03AtU_exact

end Li2Lean.P0.Q11Data
end
