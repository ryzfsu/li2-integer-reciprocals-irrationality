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
def q11EdgeS002G032082F04U : Rat := ((34694735981661606348541 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082F04LogArgument : Rat := ((1204705673802940477751327142067871755172828681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082F04AtanArgument : Rat := ((34694735981661606348541 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082F04U_exact : q11EdgeS002G032082X + frequencyEdge 4 = q11EdgeS002G032082F04U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 2 + (9 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (34694735981661606348541 : Int) * 5037412290602236045000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G032082X + frequencyEdge 4) = N3.frac (34694735981661606348541) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082F04U = N3.frac (34694735981661606348541) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34694735981661606348541 : Int) * 5037412290602236045000 = (34694735981661606348541 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X + frequencyEdge 4) = q11EdgeS002G032082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082F04LogArgument_exact : q11EdgeS002G032082F04U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082F04LogArgument := by
  have hBridge1 : q11EdgeS002G032082F04U = N3.frac (34694735981661606348541) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34694735981661606348541 : Int) * (34694735981661606348541 : Int) * (25375522585510466609490674353897242025000000 : Int) = (1203724704837204547533404642067871755172828681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082F04U * q11EdgeS002G032082F04U) = N3.frac (1203724704837204547533404642067871755172828681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04U ^ 2) = (q11EdgeS002G032082F04U * q11EdgeS002G032082F04U) := pow_two q11EdgeS002G032082F04U
  have hBridge8 : (q11EdgeS002G032082F04U ^ 2) = N3.frac (1203724704837204547533404642067871755172828681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1203724704837204547533404642067871755172828681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082F04U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082F04LogArgument = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 = (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082F04U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082F04AtanArgument_exact : q11EdgeS002G032082F04U / q11EdgeS002G032082Y = q11EdgeS002G032082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G032082F04U = N3.frac (34694735981661606348541) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34694735981661606348541 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (34694735981661606348541 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082F04U / q11EdgeS002G032082Y) = N3.frac (34694735981661606348541) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082F04AtanArgument = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34694735981661606348541 : Int) * 990438774350000000000 = (34694735981661606348541 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082F04U / q11EdgeS002G032082Y) = q11EdgeS002G032082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082F04LogK : Int := 6
def q11EdgeS002G032082F04LogDown : Rat := ((50976008995 : Rat) / 68719476736)
def q11EdgeS002G032082F04LogUp : Rat := ((815616143921 : Rat) / 1099511627776)
def q11EdgeS002G032082F04LogY : Rat := ((-17743467741 : Rat) / 119695485731)
theorem q11EdgeS002G032082F04LogK_exact : logRed q11EdgeS002G032082F04LogArgument = q11EdgeS002G032082F04LogK := by
  have hBridge1 : q11EdgeS002G032082F04LogArgument = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-990881972591972302962361483021512698358279 : Int) * 1204705673802940477751327142067871755172828681 + (47042228605460079637870947559589498017654369 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082F04LogArgument.num = (1204705673802940477751327142067871755172828681 : Int) ∧ q11EdgeS002G032082F04LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (-990881972591972302962361483021512698358279) (47042228605460079637870947559589498017654369) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1204705673802940477751327142067871755172828681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1204705673802940477751327142067871755172828681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1204705673802940477751327142067871755172828681 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1204705673802940477751327142067871755172828681 : Int) * 1 * (812016722736334931503701579324711744800000000 : Int) = (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082F04LogArgument / pow2z (5 : Int)) = N3.frac (1204705673802940477751327142067871755172828681) (812016722736334931503701579324711744800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (812016722736334931503701579324711744800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812016722736334931503701579324711744799999999 rfl
  have hInt41 : (4 : Int) * 812016722736334931503701579324711744800000000 < (1204705673802940477751327142067871755172828681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366050130463481707239175108904768286318486042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G032082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1204705673802940477751327142067871755172828681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G032082F04LogDown_exact : rdn (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK) = q11EdgeS002G032082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogArgument = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1624033445472669863007403158649423489600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204705673802940477751327142067871755172828681 : Int) * 1 * (1624033445472669863007403158649423489600000000 : Int) = (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK) = N3.frac (1204705673802940477751327142067871755172828681) (1624033445472669863007403158649423489600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1624033445472669863007403158649423489600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815616143920 : Int) * 1624033445472669863007403158649423489600000000 ≤ (1204705673802940477751327142067871755172828681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 523389534307999448864898483468788020689043456 rfl
  have hInt18 : (1204705673802940477751327142067871755172828681 : Int) * 1099511627776 < ((815616143920 : Int)+1) * 1624033445472669863007403158649423489600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1100643911164670414142504675180635468910956543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK)) = N3.frac (815616143920) 1099511627776 := root129_rdn_cert (815616143920 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F04LogDown = N3.frac (50976008995) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815616143920 : Int) * 68719476736 = (50976008995 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK)) = q11EdgeS002G032082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F04LogUp_exact : rup (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK) = q11EdgeS002G032082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G032082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G032082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogArgument = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1624033445472669863007403158649423489600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1204705673802940477751327142067871755172828681 : Int) * 1 * (1624033445472669863007403158649423489600000000 : Int) = (1204705673802940477751327142067871755172828681 : Int) * 25375522585510466609490674353897242025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK) = N3.frac (1204705673802940477751327142067871755172828681) (1624033445472669863007403158649423489600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1624033445472669863007403158649423489600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815616143921 : Int)-1) * 1624033445472669863007403158649423489600000000 < (1204705673802940477751327142067871755172828681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523389534307999448864898483468788020689043455 rfl
  have hInt18 : (1204705673802940477751327142067871755172828681 : Int) * 1099511627776 ≤ (815616143921 : Int) * 1624033445472669863007403158649423489600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1100643911164670414142504675180635468910956544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK)) = N3.frac (815616143921) 1099511627776 := root129_rup_cert (815616143921 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082F04LogUp = N3.frac (815616143921) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815616143921 : Int) * 1099511627776 = (815616143921 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082F04LogArgument / pow2z q11EdgeS002G032082F04LogK)) = q11EdgeS002G032082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082F04LogY_exact : logCoordinate q11EdgeS002G032082F04LogDown = q11EdgeS002G032082F04LogY := by
  have hBridge1 : q11EdgeS002G032082F04LogDown = N3.frac (50976008995) (68719476736) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((50976008995 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-17743467741 : Int) * 68719476736 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082F04LogDown - (1 : Rat)) = N3.frac (-17743467741) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((50976008995 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (119695485731 : Int) * 68719476736 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082F04LogDown + (1 : Rat)) = N3.frac (119695485731) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17743467741 : Int) * 68719476736 * (119695485731 : Int) = (-17743467741 : Int) * 68719476736 * (119695485731 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082F04LogDown - (1 : Rat)) / (q11EdgeS002G032082F04LogDown + (1 : Rat))) = N3.frac (-17743467741) (119695485731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082F04LogDown = ((q11EdgeS002G032082F04LogDown - (1 : Rat)) / (q11EdgeS002G032082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082F04LogDown = N3.frac (-17743467741) (119695485731) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt23 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17743467741 : Int) * 119695485731 = (-17743467741 : Int) * 119695485731 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082F04LogDown = q11EdgeS002G032082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082F04LogH0 : Rat := ((234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492 : Rat) / 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385)
def q11EdgeS002G032082F04LogH1 : Rat := ((16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041 : Rat) / 48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355)
def q11EdgeS002G032082F04LogH2 : Rat := ((230058306490704364704851224643940071432620178475939217644052504407392 : Rat) / 1132210969628049876205202467087524610678341695252365549694186048684185)
def q11EdgeS002G032082F04LogH3 : Rat := ((2297179511642755051233243154962641572554150631 : Rat) / 15805266061799968330577181000004395562676810717)
def q11EdgeS002G032082F04LogH4 : Rat := ((160430578175463439435700 : Rat) / 1418373921133622435831739)
def q11EdgeS002G032082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F04LogP1 : Rat := ((314830647475907643081 : Rat) / 14327009304380024604361)
def q11EdgeS002G032082F04LogP2 : Rat := ((99118336590099231593360691556912487172561 : Rat) / 205263195607791796501002350649407734580218321)
def q11EdgeS002G032082F04LogP3 : Rat := ((31205490085395888829443955134735654585679018420638151244700441 : Rat) / 2940807713319610068065460953474089897865822585071079349855028697881)
def q11EdgeS002G032082F04LogP4 : Rat := ((9824444648388204169042183916935566991132595471540658541812380768029920368191298721 : Rat) / 42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041)
def q11EdgeS002G032082F04LogP5 : Rat := ((3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401 : Rat) / 603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801)
def q11EdgeS002G032082F04LogP6 : Rat := ((973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481 : Rat) / 8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161)
theorem q11EdgeS002G032082F04LogH6_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 6 0 = q11EdgeS002G032082F04LogH6 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082F04LogH5_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 5 1 = q11EdgeS002G032082F04LogH5 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14327009304380024604361 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH6)) = q11EdgeS002G032082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 5 0 q11EdgeS002G032082F04LogH6 q11EdgeS002G032082F04LogH5 q11EdgeS002G032082F04LogH6_exact hBridge32
theorem q11EdgeS002G032082F04LogH4_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 4 2 = q11EdgeS002G032082F04LogH4 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH4 = N3.frac (160430578175463439435700) (1418373921133622435831739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157597102348180270647971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (1 : Int) * (157597102348180270647971 : Int) = (314830647475907643081 : Int) * 14327009304380024604361 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH5) = N3.frac (314830647475907643081) (157597102348180270647971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157597102348180270647971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1418373921133622435831739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157597102348180270647971 + (314830647475907643081 : Int) * 9) * (1418373921133622435831739 : Int) = (160430578175463439435700 : Int) * 9 * 157597102348180270647971 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH5)) = N3.frac (160430578175463439435700) (1418373921133622435831739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1418373921133622435831739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1418373921133622435831739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (160430578175463439435700 : Int) * 1418373921133622435831739 = (160430578175463439435700 : Int) * 1418373921133622435831739 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH5)) = q11EdgeS002G032082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 4 1 q11EdgeS002G032082F04LogH5 q11EdgeS002G032082F04LogH4 q11EdgeS002G032082F04LogH5_exact hBridge32
theorem q11EdgeS002G032082F04LogH3_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 3 3 = q11EdgeS002G032082F04LogH3 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH3 = N3.frac (2297179511642755051233243154962641572554150631) (15805266061799968330577181000004395562676810717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH4 = N3.frac (160430578175463439435700) (1418373921133622435831739) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1418373921133622435831739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2257895151685709761511025857143485080382401531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (160430578175463439435700 : Int) * (2257895151685709761511025857143485080382401531 : Int) = (5612051422435041388888185402736641738821300 : Int) * 14327009304380024604361 * 1418373921133622435831739 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH4) = N3.frac (5612051422435041388888185402736641738821300) (2257895151685709761511025857143485080382401531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2257895151685709761511025857143485080382401531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15805266061799968330577181000004395562676810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2257895151685709761511025857143485080382401531 + (5612051422435041388888185402736641738821300 : Int) * 7) * (15805266061799968330577181000004395562676810717 : Int) = (2297179511642755051233243154962641572554150631 : Int) * 7 * 2257895151685709761511025857143485080382401531 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH4)) = N3.frac (2297179511642755051233243154962641572554150631) (15805266061799968330577181000004395562676810717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15805266061799968330577181000004395562676810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15805266061799968330577181000004395562676810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2297179511642755051233243154962641572554150631 : Int) * 15805266061799968330577181000004395562676810717 = (2297179511642755051233243154962641572554150631 : Int) * 15805266061799968330577181000004395562676810717 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH4)) = q11EdgeS002G032082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 3 2 q11EdgeS002G032082F04LogH4 q11EdgeS002G032082F04LogH3 q11EdgeS002G032082F04LogH4_exact hBridge32
theorem q11EdgeS002G032082F04LogH2_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 2 4 = q11EdgeS002G032082F04LogH2 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH2 = N3.frac (230058306490704364704851224643940071432620178475939217644052504407392) (1132210969628049876205202467087524610678341695252365549694186048684185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH3 = N3.frac (2297179511642755051233243154962641572554150631) (15805266061799968330577181000004395562676810717) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15805266061799968330577181000004395562676810717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226442193925609975241040493417504922135668339050473109938837209736837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (2297179511642755051233243154962641572554150631 : Int) * (226442193925609975241040493417504922135668339050473109938837209736837 : Int) = (723222513018877892762146245287029859390367885093221541043058934111 : Int) * 14327009304380024604361 * 15805266061799968330577181000004395562676810717 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH3) = N3.frac (723222513018877892762146245287029859390367885093221541043058934111) (226442193925609975241040493417504922135668339050473109938837209736837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226442193925609975241040493417504922135668339050473109938837209736837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1132210969628049876205202467087524610678341695252365549694186048684185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226442193925609975241040493417504922135668339050473109938837209736837 + (723222513018877892762146245287029859390367885093221541043058934111 : Int) * 5) * (1132210969628049876205202467087524610678341695252365549694186048684185 : Int) = (230058306490704364704851224643940071432620178475939217644052504407392 : Int) * 5 * 226442193925609975241040493417504922135668339050473109938837209736837 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH3)) = N3.frac (230058306490704364704851224643940071432620178475939217644052504407392) (1132210969628049876205202467087524610678341695252365549694186048684185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1132210969628049876205202467087524610678341695252365549694186048684185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1132210969628049876205202467087524610678341695252365549694186048684185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (230058306490704364704851224643940071432620178475939217644052504407392 : Int) * 1132210969628049876205202467087524610678341695252365549694186048684185 = (230058306490704364704851224643940071432620178475939217644052504407392 : Int) * 1132210969628049876205202467087524610678341695252365549694186048684185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH3)) = q11EdgeS002G032082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 2 3 q11EdgeS002G032082F04LogH3 q11EdgeS002G032082F04LogH2 q11EdgeS002G032082F04LogH3_exact hBridge32
theorem q11EdgeS002G032082F04LogH1_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 1 5 = q11EdgeS002G032082F04LogH1 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH1 = N3.frac (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041) (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH2 = N3.frac (230058306490704364704851224643940071432620178475939217644052504407392) (1132210969628049876205202467087524610678341695252365549694186048684185) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1132210969628049876205202467087524610678341695252365549694186048684185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (230058306490704364704851224643940071432620178475939217644052504407392 : Int) * (16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785 : Int) = (72429405589679261038949713535639187845412010519744466062316665401345691912561291354054752 : Int) * 14327009304380024604361 * 1132210969628049876205202467087524610678341695252365549694186048684185 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH2) = N3.frac (72429405589679261038949713535639187845412010519744466062316665401345691912561291354054752) (16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785 + (72429405589679261038949713535639187845412010519744466062316665401345691912561291354054752 : Int) * 3) * (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 : Int) = (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041 : Int) * 3 * 16221197096382200021554067800699575975122416883303661217047528124277194790350373289262730785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH2)) = N3.frac (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041) (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041 : Int) * 48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 = (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041 : Int) * 48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH2)) = q11EdgeS002G032082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 1 4 q11EdgeS002G032082F04LogH2 q11EdgeS002G032082F04LogH1 q11EdgeS002G032082F04LogH2_exact hBridge32
theorem q11EdgeS002G032082F04LogH0_exact : hsum (q11EdgeS002G032082F04LogY ^ 2) 0 6 = q11EdgeS002G032082F04LogH0 := by
  have hBridge1 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt2 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge6 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge8 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082F04LogH0 = N3.frac (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492) (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082F04LogH1 = N3.frac (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041) (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355) := rfl
  have hInt19 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (314830647475907643081 : Int) * (16438485313151237804670916941306493538658652914862894615234478120481231866088057163324895041 : Int) * (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) = (1725112991554200869366281399744488373480503387386105298301972511325325672748268735529333357721823666471338287107 : Int) * 14327009304380024604361 * 48663591289146600064662203402098727925367250649910983651142584372831584371051119867788192355 := rfl
  have hBridge23 : ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH1) = N3.frac (1725112991554200869366281399744488373480503387386105298301972511325325672748268735529333357721823666471338287107) (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 + (1725112991554200869366281399744488373480503387386105298301972511325325672748268735529333357721823666471338287107 : Int) * 1) * (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) = (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492 : Int) * 1 * 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH1)) = N3.frac (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492) (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492 : Int) * 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 = (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492 : Int) * 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082F04LogY ^ 2) * q11EdgeS002G032082F04LogH1)) = q11EdgeS002G032082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 0 5 q11EdgeS002G032082F04LogH1 q11EdgeS002G032082F04LogH0 q11EdgeS002G032082F04LogH1_exact hBridge32
theorem q11EdgeS002G032082F04LogP0_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F04LogP0 := by
  have hBridge1 : q11EdgeS002G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082F04LogP1_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F04LogP1 := by
  have hBridge1 : q11EdgeS002G032082F04LogP1 = N3.frac (314830647475907643081) (14327009304380024604361) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (314830647475907643081 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 1 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP0 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (314830647475907643081 : Int) * 14327009304380024604361 = (314830647475907643081 : Int) * 14327009304380024604361 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP0 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 0 q11EdgeS002G032082F04LogP0 q11EdgeS002G032082F04LogP1 q11EdgeS002G032082F04LogP0_exact hBridge19
theorem q11EdgeS002G032082F04LogP2_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F04LogP2 := by
  have hBridge1 : q11EdgeS002G032082F04LogP2 = N3.frac (99118336590099231593360691556912487172561) (205263195607791796501002350649407734580218321) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP1 = N3.frac (314830647475907643081) (14327009304380024604361) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (205263195607791796501002350649407734580218321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (314830647475907643081 : Int) * (314830647475907643081 : Int) * (205263195607791796501002350649407734580218321 : Int) = (99118336590099231593360691556912487172561 : Int) * 14327009304380024604361 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP1 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (99118336590099231593360691556912487172561) (205263195607791796501002350649407734580218321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (205263195607791796501002350649407734580218321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (205263195607791796501002350649407734580218321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99118336590099231593360691556912487172561 : Int) * 205263195607791796501002350649407734580218321 = (99118336590099231593360691556912487172561 : Int) * 205263195607791796501002350649407734580218321 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP1 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 1 q11EdgeS002G032082F04LogP1 q11EdgeS002G032082F04LogP2 q11EdgeS002G032082F04LogP1_exact hBridge19
theorem q11EdgeS002G032082F04LogP3_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F04LogP3 := by
  have hBridge1 : q11EdgeS002G032082F04LogP3 = N3.frac (31205490085395888829443955134735654585679018420638151244700441) (2940807713319610068065460953474089897865822585071079349855028697881) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP2 = N3.frac (99118336590099231593360691556912487172561) (205263195607791796501002350649407734580218321) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (205263195607791796501002350649407734580218321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2940807713319610068065460953474089897865822585071079349855028697881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99118336590099231593360691556912487172561 : Int) * (314830647475907643081 : Int) * (2940807713319610068065460953474089897865822585071079349855028697881 : Int) = (31205490085395888829443955134735654585679018420638151244700441 : Int) * 205263195607791796501002350649407734580218321 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP2 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (31205490085395888829443955134735654585679018420638151244700441) (2940807713319610068065460953474089897865822585071079349855028697881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2940807713319610068065460953474089897865822585071079349855028697881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2940807713319610068065460953474089897865822585071079349855028697881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31205490085395888829443955134735654585679018420638151244700441 : Int) * 2940807713319610068065460953474089897865822585071079349855028697881 = (31205490085395888829443955134735654585679018420638151244700441 : Int) * 2940807713319610068065460953474089897865822585071079349855028697881 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP2 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 2 q11EdgeS002G032082F04LogP2 q11EdgeS002G032082F04LogP3 q11EdgeS002G032082F04LogP2_exact hBridge19
theorem q11EdgeS002G032082F04LogP4_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F04LogP4 := by
  have hBridge1 : q11EdgeS002G032082F04LogP4 = N3.frac (9824444648388204169042183916935566991132595471540658541812380768029920368191298721) (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP3 = N3.frac (31205490085395888829443955134735654585679018420638151244700441) (2940807713319610068065460953474089897865822585071079349855028697881) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (2940807713319610068065460953474089897865822585071079349855028697881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31205490085395888829443955134735654585679018420638151244700441 : Int) * (314830647475907643081 : Int) * (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 : Int) = (9824444648388204169042183916935566991132595471540658541812380768029920368191298721 : Int) * 2940807713319610068065460953474089897865822585071079349855028697881 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP3 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (9824444648388204169042183916935566991132595471540658541812380768029920368191298721) (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9824444648388204169042183916935566991132595471540658541812380768029920368191298721 : Int) * 42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 = (9824444648388204169042183916935566991132595471540658541812380768029920368191298721 : Int) * 42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP3 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 3 q11EdgeS002G032082F04LogP3 q11EdgeS002G032082F04LogP4 q11EdgeS002G032082F04LogP3_exact hBridge19
theorem q11EdgeS002G032082F04LogP5_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F04LogP5 := by
  have hBridge1 : q11EdgeS002G032082F04LogP5 = N3.frac (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401) (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP4 = N3.frac (9824444648388204169042183916935566991132595471540658541812380768029920368191298721) (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9824444648388204169042183916935566991132595471540658541812380768029920368191298721 : Int) * (314830647475907643081 : Int) * (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 : Int) = (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401 : Int) * 42132979471122597458581994287531366169149134761827691472850722400719986468442528024059041 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP4 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401) (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401 : Int) * 603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 = (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401 : Int) * 603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP4 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 4 q11EdgeS002G032082F04LogP4 q11EdgeS002G032082F04LogP5 q11EdgeS002G032082F04LogP4_exact hBridge19
theorem q11EdgeS002G032082F04LogP6_exact : (q11EdgeS002G032082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F04LogP6 := by
  have hBridge1 : q11EdgeS002G032082F04LogP6 = N3.frac (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481) (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161) := rfl
  have hBridge2 : q11EdgeS002G032082F04LogP5 = N3.frac (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401) (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801) := rfl
  have hBridge3 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hInt4 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge8 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge10 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge9.trans hBridge8
  have hInt11 : (603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3093036269743274122901822144472902666303848661984711953139997008305757166294596794216739184243519799401 : Int) * (314830647475907643081 : Int) * (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 : Int) = (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481 : Int) * 603639588904026021967814486928061020760427961000063879918242803655460531585276854349189761576527156145330077801 * 14327009304380024604361 := rfl
  have hBridge15 : (q11EdgeS002G032082F04LogP5 * (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481) (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481 : Int) * 8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 = (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481 : Int) * 8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 := rfl
  have hBridge19 : (q11EdgeS002G032082F04LogP5 * (q11EdgeS002G032082F04LogY ^ 2)) = q11EdgeS002G032082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04LogY ^ 2) 5 q11EdgeS002G032082F04LogP5 q11EdgeS002G032082F04LogP6 q11EdgeS002G032082F04LogP5_exact hBridge19
def q11EdgeS002G032082F04LogPositive : QI := ⟨((4244340866169 : Rat) / 1099511627776), ((4244340866247 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082F04LogPositive_exact : logPos q11EdgeS002G032082F04LogArgument q11EdgeS002G032082F04LogK = q11EdgeS002G032082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082F04LogArgument q11EdgeS002G032082F04LogK q11EdgeS002G032082F04LogDown q11EdgeS002G032082F04LogUp q11EdgeS002G032082F04LogY q11EdgeS002G032082F04LogH0 q11EdgeS002G032082F04LogP6 q11EdgeS002G032082F04LogPositive
    q11EdgeS002G032082F04LogDown_exact q11EdgeS002G032082F04LogUp_exact q11EdgeS002G032082F04LogY_exact q11EdgeS002G032082F04LogH0_exact q11EdgeS002G032082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04LogDown = N3.frac (50976008995) (68719476736) := rfl
  have hBridge5 : q11EdgeS002G032082F04LogUp = N3.frac (815616143921) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082F04LogY = N3.frac (-17743467741) (119695485731) := rfl
  have hBridge7 : q11EdgeS002G032082F04LogH0 = N3.frac (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492) (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385) := rfl
  have hBridge8 : q11EdgeS002G032082F04LogP6 = N3.frac (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481) (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt11 : (0 : Int) * 68719476736 < (50976008995 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50976008994 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (119695485731 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119695485730 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17743467741 : Int) * 1 < (0 : Int) * 119695485731 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17743467740 rfl
  have hBridge16 : q11EdgeS002G032082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082F04LogY) = N3.frac (17743467741) (119695485731) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17743467741) (119695485731))
  have hInt18 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17743467741 : Int) * (234126354719604219326974858867047981366245268372410699066825451918677630333079857659967391564684778782423418240492 : Int) * (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) = (-4154213422285220565915667139425493665271142025659756813295476209396803089193325539566503159339899887159651179353120781968572 : Int) * 119695485731 * 232401241728050018457608577467303492992764764985024593768523479407352304660331588924438058206962955115952079953385 := rfl
  have hBridge22 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0) = N3.frac (-4154213422285220565915667139425493665271142025659756813295476209396803089193325539566503159339899887159651179353120781968572) (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4154213422285220565915667139425493665271142025659756813295476209396803089193325539566503159339899887159651179353120781968572 : Int) * (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) = (-8308426844570441131831334278850987330542284051319513626590952418793606178386651079133006318679799774319302358706241563937144 : Int) * 1 * 27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) = N3.frac (-8308426844570441131831334278850987330542284051319513626590952418793606178386651079133006318679799774319302358706241563937144) (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1035168454826061144524437096481029533850532688716058051218018495278380474606330407811171664609781207356312046418645748268182282314729448936792691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17743467741 : Int) * (973782611469741117109107924005635121536817951834116422840158648976509995943598575341768790046546260653359162127487825594481 : Int) * (1035168454826061144524437096481029533850532688716058051218018495278380474606330407811171664609781207356312046418645748268182282314729448936792691 : Int) = (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 119695485731 * 8648350006720113875740875717362684018185069147953011795427094621164485080912549154749640159675147735386836452944472393138078373890161 := rfl
  have hBridge32 : ((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) = N3.frac (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421) (1035168454826061144524437096481029533850532688716058051218018495278380474606330407811171664609781207356312046418645748268182282314729448936792691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (119695485731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17743467741 : Int) * (-17743467741 : Int) * (14327009304380024604361 : Int) = (314830647475907643081 : Int) * 119695485731 * 119695485731 := rfl
  have hBridge37 : (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) = N3.frac (314830647475907643081) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082F04LogY ^ 2) = (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogY) := pow_two q11EdgeS002G032082F04LogY
  have hBridge39 : (q11EdgeS002G032082F04LogY ^ 2) = N3.frac (314830647475907643081) (14327009304380024604361) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 14327009304380024604361 - (314830647475907643081 : Int) * 1) * (14327009304380024604361 : Int) = (14012178656904116961280 : Int) * 1 * 14327009304380024604361 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2)) = N3.frac (14012178656904116961280) (14327009304380024604361) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1035168454826061144524437096481029533850532688716058051218018495278380474606330407811171664609781207356312046418645748268182282314729448936792691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14327009304380024604361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1012421016895669814053326721366195728719960941623872902327624453085974548654129487248208590005303331515774207136830258070604702345487076483399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (14012178656904116961280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 14327009304380024604361 * (1012421016895669814053326721366195728719960941623872902327624453085974548654129487248208590005303331515774207136830258070604702345487076483399680 : Int) = (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 1035168454826061144524437096481029533850532688716058051218018495278380474606330407811171664609781207356312046418645748268182282314729448936792691 * (14012178656904116961280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))) = N3.frac (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421) (1012421016895669814053326721366195728719960941623872902327624453085974548654129487248208590005303331515774207136830258070604702345487076483399680) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1012421016895669814053326721366195728719960941623872902327624453085974548654129487248208590005303331515774207136830258070604702345487076483399680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * (506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 : Int) = (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 1 * 1012421016895669814053326721366195728719960941623872902327624453085974548654129487248208590005303331515774207136830258070604702345487076483399680 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2)))) = N3.frac (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421) (506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G032082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G032082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815616143921 : Int) * 68719476736 - (50976008995 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge71 : (q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815616143920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (50976008995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 68719476736 * (815616143920 : Int) = (1 : Int) * 1099511627776 * (50976008995 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) / q11EdgeS002G032082F04LogDown) = N3.frac (1) (815616143920) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8308426844570441131831334278850987330542284051319513626590952418793606178386651079133006318679799774319302358706241563937144 : Int) * 506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 - (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435) * (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) = (-11641916131724343021976897832110343161993239336113412689341042288933736262080627473828059798661287006944141682031308427008495141271549844997759849 : Int) * 27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 * 506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) = N3.frac (-11641916131724343021976897832110343161993239336113412689341042288933736262080627473828059798661287006944141682031308427008495141271549844997759849) (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11641916131724343021976897832110343161993239336113412689341042288933736262080627473828059798661287006944141682031308427008495141271549844997759849 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680) * (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Int) = (14349355556857659235255805283416034187709978237985508372683742341490807938693322407767963562142319187052297850965324942919669489878006306002826193721206792532711 : Int) * 38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogK : Rat) * L2.lo)) = N3.frac (14349355556857659235255805283416034187709978237985508372683742341490807938693322407767963562142319187052297850965324942919669489878006306002826193721206792532711) (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8308426844570441131831334278850987330542284051319513626590952418793606178386651079133006318679799774319302358706241563937144 : Int) * 506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 + (17278280353360088109046759626881466281205143672158336531902670587436847779789282177030232576071495464367055876495869162805907771137421 : Int) * 27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435) * (7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536 : Int) = (-2328383225812697569511888852663428435890698705761564112765731692604144998323070583148102068679726238045826276103756364405626258039888009648519403 : Int) * 27817379513126492766746974112620833364561933413504579692104373646341210118960684503833633233304881838927035636540165412649435 * 506210508447834907026663360683097864359980470811936451163812226542987274327064743624104295002651665757887103568415129035302351172743538241699840 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) = N3.frac (-2328383225812697569511888852663428435890698705761564112765731692604144998323070583148102068679726238045826276103756364405626258039888009648519403) (7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815616143920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2328383225812697569511888852663428435890698705761564112765731692604144998323070583148102068679726238045826276103756364405626258039888009648519403 : Int) * 815616143920 + (1 : Int) * 7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536) * (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) = (-11641916129015697953451724787659398655405227488748196904077645737211199377923513008733310179617135413684370098320647438912464668984336181027445911 : Int) * 7795641830096657568210615754519707111143699250503821347922708288762004024636797051811206143040835652671461394953592987143656208060250488922177536 * 815616143920 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) / q11EdgeS002G032082F04LogDown)) = N3.frac (-11641916129015697953451724787659398655405227488748196904077645737211199377923513008733310179617135413684370098320647438912464668984336181027445911) (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-11641916129015697953451724787659398655405227488748196904077645737211199377923513008733310179617135413684370098320647438912464668984336181027445911 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680) * (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Int) = (14349355557115975758689399252699504745269404576181386115317343294520216538985031898902379163851995500911675499128346608271172319824125753099138108569706807282969 : Int) * 38978209150483287841053078772598535555718496252519106739613541443810020123183985259056030715204178263357306974767964935718281040301252444610887680 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) / q11EdgeS002G032082F04LogDown)) + ((q11EdgeS002G032082F04LogK : Rat) * L2.hi)) = N3.frac (14349355557115975758689399252699504745269404576181386115317343294520216538985031898902379163851995500911675499128346608271172319824125753099138108569706807282969) (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4244340866169 : Int) * 3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 ≤ (14349355556857659235255805283416034187709978237985508372683742341490807938693322407767963562142319187052297850965324942919669489878006306002826193721206792532711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2942150719702135048973882436686618914438531153770848170904130781838977104623605653830188512862775190531403964300810094107654518759696991422391188748993336180736 rfl
  have hInt115 : (14349355556857659235255805283416034187709978237985508372683742341490807938693322407767963562142319187052297850965324942919669489878006306002826193721206792532711 : Int) * 1099511627776 < ((4244340866169 : Int)+1) * 3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 775100976930563757889242293671365204568436033397187979037651353534140354023548702082595178086109607838700536924467323620605620734364711745608811251006663819263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogK : Rat) * L2.lo))) = N3.frac (4244340866169) 1099511627776 := root129_rdn_cert (4244340866169 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4244340866247 : Int)-1) * 3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 < (14349355557115975758689399252699504745269404576181386115317343294520216538985031898902379163851995500911675499128346608271172319824125753099138108569706807282969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 735791240892480729238935311856996713418677677991041643176874863460183823702659298842536731394432410067924851339664690959935429111975988784146838765177032146943 rfl
  have hInt119 : (14349355557115975758689399252699504745269404576181386115317343294520216538985031898902379163851995500911675499128346608271172319824125753099138108569706807282969 : Int) * 1099511627776 ≤ (4244340866247 : Int) * 3717251696632698806863124730357984119006967187168036149941782135373117458647154355912783690948884798370104501225277417728260139494061703168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2981460455740218077624189418500987405588289509176994506764907271912933634944495057070246959554452388302179649885612726768324710382085714383853161234822967853056 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) / q11EdgeS002G032082F04LogDown)) + ((q11EdgeS002G032082F04LogK : Rat) * L2.hi))) = N3.frac (4244340866247) 1099511627776 := root129_rup_cert (4244340866247 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082F04LogPositive.lo = N3.frac (4244340866169) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G032082F04LogPositive.hi = N3.frac (4244340866247) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4244340866169 : Int) * 1099511627776 = (4244340866169 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogK : Rat) * L2.lo))) = q11EdgeS002G032082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4244340866247 : Int) * 1099511627776 = (4244340866247 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082F04LogY * q11EdgeS002G032082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082F04LogY) * q11EdgeS002G032082F04LogP6) / ((1 : Rat) - (q11EdgeS002G032082F04LogY ^ 2))))) + ((q11EdgeS002G032082F04LogUp - q11EdgeS002G032082F04LogDown) / q11EdgeS002G032082F04LogDown)) + ((q11EdgeS002G032082F04LogK : Rat) * L2.hi))) = q11EdgeS002G032082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082F04LogValue : QI := ⟨((4244340866169 : Rat) / 1099511627776), ((4244340866247 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G032082F04LogValue_exact : logI q11EdgeS002G032082F04LogArgument = q11EdgeS002G032082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082F04LogArgument q11EdgeS002G032082F04LogK q11EdgeS002G032082F04LogPositive q11EdgeS002G032082F04LogValue q11EdgeS002G032082F04LogK_exact q11EdgeS002G032082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04LogArgument = N3.frac (1204705673802940477751327142067871755172828681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (1204705673802940477751327142067871755172828681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1204705673802940477751327142067871755172828680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F04LogPositive.lo = N3.frac (4244340866169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G032082F04LogPositive.hi = N3.frac (4244340866247) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G032082F04LogValue.lo = N3.frac (4244340866169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G032082F04LogValue.hi = N3.frac (4244340866247) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4244340866169 : Int) * 1099511627776 = (4244340866169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G032082F04LogPositive.lo = q11EdgeS002G032082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4244340866247 : Int) * 1099511627776 = (4244340866247 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G032082F04LogPositive.hi = q11EdgeS002G032082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082F04AtanMagnitude : Rat := ((34694735981661606348541 : Rat) / 990438774350000000000)
def q11EdgeS002G032082F04AtanReduced : Rat := ((990438774350000000000 : Rat) / 34694735981661606348541)
def q11EdgeS002G032082F04AtanRatio : Rat := ((990438774350000000000 : Rat) / 34694735981661606348541)
def q11EdgeS002G032082F04AtanDown : Rat := ((15694008301 : Rat) / 549755813888)
def q11EdgeS002G032082F04AtanUp : Rat := ((31388016603 : Rat) / 1099511627776)
def q11EdgeS002G032082F04AtanIndex : Nat := 0
theorem q11EdgeS002G032082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082F04AtanArgument = q11EdgeS002G032082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082F04AtanArgument = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (34694735981661606348541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34694735981661606348541 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082F04AtanMagnitude = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34694735981661606348541 : Int) * 990438774350000000000 = (34694735981661606348541 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082F04AtanArgument = q11EdgeS002G032082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082F04AtanMagnitude = q11EdgeS002G032082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G032082F04AtanMagnitude = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (34694735981661606348541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33704297207311606348540 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (34694735981661606348541 : Int) = (990438774350000000000 : Int) * 1 * (34694735981661606348541 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082F04AtanMagnitude) = N3.frac (990438774350000000000) (34694735981661606348541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082F04AtanReduced = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hInt14 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 34694735981661606348541 = (990438774350000000000 : Int) * 34694735981661606348541 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082F04AtanMagnitude) = q11EdgeS002G032082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082F04AtanIndex_exact : atIdx q11EdgeS002G032082F04AtanReduced = q11EdgeS002G032082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G032082F04AtanReduced = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34694735981661606348541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34694735981661606348540 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 34694735981661606348541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26771225786861606348540 rfl
  have hBridge13 : q11EdgeS002G032082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082F04AtanIndex]
theorem q11EdgeS002G032082F04AtanRatio_exact : (q11EdgeS002G032082F04AtanReduced - (q11EdgeS002G032082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082F04AtanReduced * ((q11EdgeS002G032082F04AtanIndex : Rat) / 4)) = q11EdgeS002G032082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G032082F04AtanReduced = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 34694735981661606348541) * (34694735981661606348541 : Int) = (990438774350000000000 : Int) * 34694735981661606348541 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082F04AtanReduced - ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (34694735981661606348541) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34694735981661606348541 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082F04AtanReduced * ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082F04AtanReduced * ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (34694735981661606348541 : Int) = (990438774350000000000 : Int) * 34694735981661606348541 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F04AtanReduced - ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F04AtanReduced * ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (34694735981661606348541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082F04AtanRatio = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hInt35 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34694735981661606348541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 34694735981661606348541 = (990438774350000000000 : Int) * 34694735981661606348541 := rfl
  have hBridge38 : ((q11EdgeS002G032082F04AtanReduced - ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082F04AtanReduced * ((q11EdgeS002G032082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082F04AtanDown_exact : rdn q11EdgeS002G032082F04AtanRatio = q11EdgeS002G032082F04AtanDown := by
  have hBridge1 : q11EdgeS002G032082F04AtanRatio = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hInt2 : 0 < (34694735981661606348541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (31388016602 : Int) * 34694735981661606348541 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633588731606493522318 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((31388016602 : Int)+1) * 34694735981661606348541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31061147250055112826222 rfl
  have hBridge5 : (rdn q11EdgeS002G032082F04AtanRatio) = N3.frac (31388016602) 1099511627776 := root129_rdn_cert (31388016602 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31388016602 : Int) * 549755813888 = (15694008301 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082F04AtanRatio) = q11EdgeS002G032082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082F04AtanUp_exact : rup q11EdgeS002G032082F04AtanRatio = q11EdgeS002G032082F04AtanUp := by
  have hBridge1 : q11EdgeS002G032082F04AtanRatio = N3.frac (990438774350000000000) (34694735981661606348541) := rfl
  have hInt2 : 0 < (34694735981661606348541 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((31388016603 : Int)-1) * 34694735981661606348541 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3633588731606493522317 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (31388016603 : Int) * 34694735981661606348541 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31061147250055112826223 rfl
  have hBridge5 : (rup q11EdgeS002G032082F04AtanRatio) = N3.frac (31388016603) 1099511627776 := root129_rup_cert (31388016603 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082F04AtanUp = N3.frac (31388016603) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31388016603 : Int) * 1099511627776 = (31388016603 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082F04AtanRatio) = q11EdgeS002G032082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082F04AtanH0 : Rat := ((8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G032082F04AtanH1 : Rat := ((9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G032082F04AtanH2 : Rat := ((19120511336264798444333491075571339202122741307105899172928236456191228317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G032082F04AtanH3 : Rat := ((9037313308954678613057280727579727704587177166639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G032082F04AtanH4 : Rat := ((3322329286871263518282575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G032082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082F04AtanP1 : Rat := ((246301896551856906601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G032082F04AtanP2 : Rat := ((60664624245041621137588476355224837373201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G032082F04AtanP3 : Rat := ((14941812005159511761082412647526838117650275865713998437399801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G032082F04AtanP4 : Rat := ((3680196634792091681369910459382657962352293447381374146879822750169097925752986401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G032082F04AtanP5 : Rat := ((906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G032082F04AtanP6 : Rat := ((223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G032082F04AtanH6_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 6 0 = q11EdgeS002G032082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082F04AtanH5_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 5 1 = q11EdgeS002G032082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-246301896551856906601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH6)) = q11EdgeS002G032082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 5 0 q11EdgeS002G032082F04AtanH6 q11EdgeS002G032082F04AtanH5 q11EdgeS002G032082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dd75caa0c7ee5213 : q11EdgeS002G032082F04AtanH4 = N3.frac (3322329286871263518282575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanH4_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 4 2 = q11EdgeS002G032082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH4 = N3.frac (3322329286871263518282575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd75caa0c7ee5213
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-246301896551856906601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-246301896551856906601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH5) = N3.frac (-246301896551856906601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-246301896551856906601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322329286871263518282575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH5)) = N3.frac (3322329286871263518282575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322329286871263518282575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322329286871263518282575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH5)) = q11EdgeS002G032082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 4 1 q11EdgeS002G032082F04AtanH5 q11EdgeS002G032082F04AtanH4 q11EdgeS002G032082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_174ffb9dd04ddacd : q11EdgeS002G032082F04AtanH3 = N3.frac (9037313308954678613057280727579727704587177166639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanH3_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 3 3 = q11EdgeS002G032082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH3 = N3.frac (9037313308954678613057280727579727704587177166639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_174ffb9dd04ddacd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH4 = N3.frac (3322329286871263518282575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_dd75caa0c7ee5213
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-246301896551856906601 : Int) * (3322329286871263518282575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-818296004326170475431310693181925647700777575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH4) = N3.frac (-818296004326170475431310693181925647700777575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-818296004326170475431310693181925647700777575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9037313308954678613057280727579727704587177166639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH4)) = N3.frac (9037313308954678613057280727579727704587177166639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9037313308954678613057280727579727704587177166639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9037313308954678613057280727579727704587177166639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH4)) = q11EdgeS002G032082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 3 2 q11EdgeS002G032082F04AtanH4 q11EdgeS002G032082F04AtanH3 q11EdgeS002G032082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec0cf19e47d466a8 : q11EdgeS002G032082F04AtanH2 = N3.frac (19120511336264798444333491075571339202122741307105899172928236456191228317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanH2_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 2 4 = q11EdgeS002G032082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH2 = N3.frac (19120511336264798444333491075571339202122741307105899172928236456191228317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec0cf19e47d466a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH3 = N3.frac (9037313308954678613057280727579727704587177166639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_174ffb9dd04ddacd
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-246301896551856906601 : Int) * (9037313308954678613057280727579727704587177166639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2225907407728874887130434932115070414346552750082471596456138436084039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH3) = N3.frac (-2225907407728874887130434932115070414346552750082471596456138436084039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2225907407728874887130434932115070414346552750082471596456138436084039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19120511336264798444333491075571339202122741307105899172928236456191228317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH3)) = N3.frac (19120511336264798444333491075571339202122741307105899172928236456191228317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19120511336264798444333491075571339202122741307105899172928236456191228317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19120511336264798444333491075571339202122741307105899172928236456191228317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH3)) = q11EdgeS002G032082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 2 3 q11EdgeS002G032082F04AtanH3 q11EdgeS002G032082F04AtanH2 q11EdgeS002G032082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_789f64fb0fdf656d : q11EdgeS002G032082F04AtanH1 = N3.frac (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanH1_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 1 5 = q11EdgeS002G032082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH1 = N3.frac (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_789f64fb0fdf656d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH2 = N3.frac (19120511336264798444333491075571339202122741307105899172928236456191228317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec0cf19e47d466a8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246301896551856906601 : Int) * (19120511336264798444333491075571339202122741307105899172928236456191228317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-4709418205163299653557633887510937610929797979436040749530681368587001406725954945530135420517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH2) = N3.frac (-4709418205163299653557633887510937610929797979436040749530681368587001406725954945530135420517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-4709418205163299653557633887510937610929797979436040749530681368587001406725954945530135420517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH2)) = N3.frac (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH2)) = q11EdgeS002G032082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 1 4 q11EdgeS002G032082F04AtanH2 q11EdgeS002G032082F04AtanH1 q11EdgeS002G032082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7edac34edc1c120f : q11EdgeS002G032082F04AtanH0 = N3.frac (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanH0_exact : hsum (-q11EdgeS002G032082F04AtanDown ^ 2) 0 6 = q11EdgeS002G032082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge8 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (-246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082F04AtanH0 = N3.frac (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7edac34edc1c120f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082F04AtanH1 = N3.frac (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_789f64fb0fdf656d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-246301896551856906601 : Int) * (9632263341516130236152106704494648016944240996246868448659973447673068402017648401603380842750363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2372444729102349442962494875178488751677695561247700451858173392482414266074293496691619855496786141971767742049846163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH1) = N3.frac (-2372444729102349442962494875178488751677695561247700451858173392482414266074293496691619855496786141971767742049846163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2372444729102349442962494875178488751677695561247700451858173392482414266074293496691619855496786141971767742049846163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH1)) = N3.frac (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082F04AtanDown ^ 2)) * q11EdgeS002G032082F04AtanH1)) = q11EdgeS002G032082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082F04AtanDown ^ 2) 0 5 q11EdgeS002G032082F04AtanH1 q11EdgeS002G032082F04AtanH0 q11EdgeS002G032082F04AtanH1_exact hBridge33
theorem q11EdgeS002G032082F04AtanP0_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e01998b479d9a02e : q11EdgeS002G032082F04AtanP1 = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP1_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP1 = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e01998b479d9a02e
  have hBridge2 : q11EdgeS002G032082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP0 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246301896551856906601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (246301896551856906601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP0 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 0 q11EdgeS002G032082F04AtanP0 q11EdgeS002G032082F04AtanP1 q11EdgeS002G032082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a5fc16ef88d9200e : q11EdgeS002G032082F04AtanP2 = N3.frac (60664624245041621137588476355224837373201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP2_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP2 = N3.frac (60664624245041621137588476355224837373201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5fc16ef88d9200e
  have hBridge2 : q11EdgeS002G032082F04AtanP1 = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e01998b479d9a02e
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246301896551856906601 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (60664624245041621137588476355224837373201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP1 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (60664624245041621137588476355224837373201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60664624245041621137588476355224837373201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (60664624245041621137588476355224837373201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP1 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 1 q11EdgeS002G032082F04AtanP1 q11EdgeS002G032082F04AtanP2 q11EdgeS002G032082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0252013c3245e035 : q11EdgeS002G032082F04AtanP3 = N3.frac (14941812005159511761082412647526838117650275865713998437399801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP3_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP3 = N3.frac (14941812005159511761082412647526838117650275865713998437399801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0252013c3245e035
  have hBridge2 : q11EdgeS002G032082F04AtanP2 = N3.frac (60664624245041621137588476355224837373201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a5fc16ef88d9200e
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60664624245041621137588476355224837373201 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (14941812005159511761082412647526838117650275865713998437399801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP2 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (14941812005159511761082412647526838117650275865713998437399801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14941812005159511761082412647526838117650275865713998437399801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (14941812005159511761082412647526838117650275865713998437399801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP2 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 2 q11EdgeS002G032082F04AtanP2 q11EdgeS002G032082F04AtanP3 q11EdgeS002G032082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_228974118523e8f9 : q11EdgeS002G032082F04AtanP4 = N3.frac (3680196634792091681369910459382657962352293447381374146879822750169097925752986401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP4_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP4 = N3.frac (3680196634792091681369910459382657962352293447381374146879822750169097925752986401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228974118523e8f9
  have hBridge2 : q11EdgeS002G032082F04AtanP3 = N3.frac (14941812005159511761082412647526838117650275865713998437399801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0252013c3245e035
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14941812005159511761082412647526838117650275865713998437399801 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (3680196634792091681369910459382657962352293447381374146879822750169097925752986401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP3 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (3680196634792091681369910459382657962352293447381374146879822750169097925752986401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3680196634792091681369910459382657962352293447381374146879822750169097925752986401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (3680196634792091681369910459382657962352293447381374146879822750169097925752986401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP3 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 3 q11EdgeS002G032082F04AtanP3 q11EdgeS002G032082F04AtanP4 q11EdgeS002G032082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_23fb76474d64c0e1 : q11EdgeS002G032082F04AtanP5 = N3.frac (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP5_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP5 = N3.frac (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23fb76474d64c0e1
  have hBridge2 : q11EdgeS002G032082F04AtanP4 = N3.frac (3680196634792091681369910459382657962352293447381374146879822750169097925752986401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_228974118523e8f9
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3680196634792091681369910459382657962352293447381374146879822750169097925752986401 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP4 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP4 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 4 q11EdgeS002G032082F04AtanP4 q11EdgeS002G032082F04AtanP5 q11EdgeS002G032082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1bbd91db816049a7 : q11EdgeS002G032082F04AtanP6 = N3.frac (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanP6_exact : (q11EdgeS002G032082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G032082F04AtanP6 = N3.frac (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1bbd91db816049a7
  have hBridge2 : q11EdgeS002G032082F04AtanP5 = N3.frac (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_23fb76474d64c0e1
  have hBridge3 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (15694008301 : Int) * (15694008301 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (246301896551856906601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082F04AtanDown ^ 2) = (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanDown) := pow_two q11EdgeS002G032082F04AtanDown
  have hBridge10 : (q11EdgeS002G032082F04AtanDown ^ 2) = N3.frac (246301896551856906601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (906439410833053677487010669555363373762134975287387266711570128112277538734130609197204944893480133001 : Int) * (246301896551856906601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082F04AtanP5 * (q11EdgeS002G032082F04AtanDown ^ 2)) = N3.frac (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082F04AtanP5 * (q11EdgeS002G032082F04AtanDown ^ 2)) = q11EdgeS002G032082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082F04AtanDown ^ 2) 5 q11EdgeS002G032082F04AtanP5 q11EdgeS002G032082F04AtanP6 q11EdgeS002G032082F04AtanP5_exact hBridge19
def q11EdgeS002G032082F04AtanSeries : QI := ⟨((538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Rat) / (45045 * 2 ^ 507)), ((538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G032082F04AtanShifted : QI := ⟨((538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Rat) / (45045 * 2 ^ 507)), ((538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G032082F04AtanPositive : QI := ⟨((555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Rat) / (859165191650390625 * 2 ^ 507)), ((555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G032082F04AtanValue : QI := ⟨((1695729331907 : Rat) / 1099511627776), ((1695729331909 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9fe936081bcb523c : q11EdgeS002G032082F04AtanSeries.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_55c4d8e2641d3e09 : q11EdgeS002G032082F04AtanSeries.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanSeries_exact : atser q11EdgeS002G032082F04AtanRatio = q11EdgeS002G032082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082F04AtanRatio q11EdgeS002G032082F04AtanDown q11EdgeS002G032082F04AtanUp q11EdgeS002G032082F04AtanH0 q11EdgeS002G032082F04AtanP6 q11EdgeS002G032082F04AtanSeries
    q11EdgeS002G032082F04AtanDown_exact q11EdgeS002G032082F04AtanUp_exact q11EdgeS002G032082F04AtanH0_exact q11EdgeS002G032082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04AtanDown = N3.frac (15694008301) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082F04AtanUp = N3.frac (31388016603) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082F04AtanH0 = N3.frac (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7edac34edc1c120f
  have hBridge7 : q11EdgeS002G032082F04AtanP6 = N3.frac (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1bbd91db816049a7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (15694008301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15694008301 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (15694008301 : Int) * (8735416449383337360672037437732669308662805285057169752632355371933048845781147131690536064827782106363306055388389669997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (137093698269314042869470386486359282749041997353633893357378301808299211001927791914053613164547086512684990155068953259955568645097 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) = N3.frac (137093698269314042869470386486359282749041997353633893357378301808299211001927791914053613164547086512684990155068953259955568645097) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (15694008301 : Int) * (223257745997528909518385214184284299386075136974063403724844525669980491264148559091497891198516835660815087547381914839601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) = N3.frac (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat)) = N3.frac (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((137093698269314042869470386486359282749041997353633893357378301808299211001927791914053613164547086512684990155068953259955568645097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) - ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat))) = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((137093698269314042869470386486359282749041997353633893357378301808299211001927791914053613164547086512684990155068953259955568645097 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3503808918947768231469015463523820738309032403480663079758024305799081416407605470079156922993518057749084804394653502309973177527901 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (538642362518751232535940885761382841408493570538226523289154691410459400053296792777328361334542012824316269619726759869977716817462942932294425746177738949 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) + ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat))) = N3.frac (538642362518751232535940885761382841408493570538226523289154691410459400053296792777328361334542012824316269619726759869977716817462942932294425746177738949) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31388016603 : Int) * 549755813888 - (15694008301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G032082F04AtanUp - q11EdgeS002G032082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((538642362518751232535940885761382841408493570538226523289154691410459400053296792777328361334542012824316269619726759869977716817462942932294425746177738949 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) + ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F04AtanUp - q11EdgeS002G032082F04AtanDown)) = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082F04AtanSeries.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe936081bcb523c
  have hBridge52 : q11EdgeS002G032082F04AtanSeries.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55c4d8e2641d3e09
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) - ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat))) = q11EdgeS002G032082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanH0) + ((q11EdgeS002G032082F04AtanDown * q11EdgeS002G032082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G032082F04AtanUp - q11EdgeS002G032082F04AtanDown)) = q11EdgeS002G032082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4eee132742fac3e2 : q11EdgeS002G032082F04AtanShifted.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3076ca2796871f72 : q11EdgeS002G032082F04AtanShifted.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanShifted_exact : atanS q11EdgeS002G032082F04AtanReduced = q11EdgeS002G032082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082F04AtanReduced q11EdgeS002G032082F04AtanRatio q11EdgeS002G032082F04AtanIndex q11EdgeS002G032082F04AtanSeries q11EdgeS002G032082F04AtanShifted
    q11EdgeS002G032082F04AtanIndex_exact q11EdgeS002G032082F04AtanRatio_exact q11EdgeS002G032082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04AtanSeries.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9fe936081bcb523c
  have hBridge5 : q11EdgeS002G032082F04AtanSeries.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_55c4d8e2641d3e09
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082F04AtanSeries.lo) = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082F04AtanSeries.hi) = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082F04AtanShifted.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4eee132742fac3e2
  have hBridge17 : q11EdgeS002G032082F04AtanShifted.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3076ca2796871f72
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082F04AtanSeries.lo) = q11EdgeS002G032082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082F04AtanSeries.hi) = q11EdgeS002G032082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_dfe16206163f87d4 : q11EdgeS002G032082F04AtanPositive.lo = N3.frac (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb9e08ad76fd152d : q11EdgeS002G032082F04AtanPositive.hi = N3.frac (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G032082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082F04AtanPositive_exact : atanP q11EdgeS002G032082F04AtanMagnitude = q11EdgeS002G032082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082F04AtanMagnitude q11EdgeS002G032082F04AtanReduced q11EdgeS002G032082F04AtanShifted q11EdgeS002G032082F04AtanPositive
    q11EdgeS002G032082F04AtanReduced_exact q11EdgeS002G032082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04AtanMagnitude = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (34694735981661606348541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33704297207311606348540 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082F04AtanShifted.lo = N3.frac (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4eee132742fac3e2
  have hBridge24 : q11EdgeS002G032082F04AtanShifted.hi = N3.frac (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3076ca2796871f72
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (538642362535916657761646924587381870609669495372509433852673200381461685849967309131715121876329023128575912666710940059475246276487046211649106021033920709 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F04AtanShifted.hi) = N3.frac (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (538642362518751232511659489953074807564413293376006445572673096854338404910573684338140727118837306916667712143381679729776559123007994161286311625909385019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F04AtanShifted.lo) = N3.frac (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082F04AtanPositive.lo = N3.frac (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfe16206163f87d4
  have hBridge46 : q11EdgeS002G032082F04AtanPositive.hi = N3.frac (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb9e08ad76fd152d
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082F04AtanShifted.hi) = q11EdgeS002G032082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082F04AtanShifted.lo) = q11EdgeS002G032082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082F04AtanValue_exact : atanI q11EdgeS002G032082F04AtanArgument = q11EdgeS002G032082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082F04AtanArgument q11EdgeS002G032082F04AtanMagnitude q11EdgeS002G032082F04AtanPositive q11EdgeS002G032082F04AtanValue
    q11EdgeS002G032082F04AtanMagnitude_exact q11EdgeS002G032082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04AtanArgument = N3.frac (34694735981661606348541) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (34694735981661606348541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34694735981661606348541 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082F04AtanPositive.lo = N3.frac (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfe16206163f87d4
  have hBridge10 : q11EdgeS002G032082F04AtanPositive.hi = N3.frac (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bb9e08ad76fd152d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1695729331907 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 156311472140798078530475497852132647925080771625139256196193664420483778411477641124065815027279266857158877278358489574204083199897674036465714586676305742201263275114496 rfl
  have hInt13 : (555189419744367969753336962110144198498916711930472499089120639376821294241074577449937829803076301322448166362963505187713969221343422620953440134269584804433072991507471 : Int) * 1099511627776 < ((1695729331907 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 203673586288600628829739663020912283255579972915900425059360192210107888724871395313231307308707922495530797249292739426309079205154590441286198316798894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G032082F04AtanPositive.lo) = N3.frac (1695729331907) 1099511627776 := root129_rdn_cert (1695729331907 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1695729331909 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 156311474629054644196056809286641279603699063678058309869489466339515383227751769086744837017957616630488663085484671205047164051875583148418216208189247210190240871350271 rfl
  have hInt17 : (555189419744695374258958974397116689911794604331755886821043232183524663136461264442318815382515136428720425452642732751483694433304323038767185954136424337461786169306097 : Int) * 1099511627776 ≤ (1695729331909 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 203673583800344063164158351586403651576961680862981371386064390291076283908597267350552285318029572722201011442166557795465998353176681329333696695285952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G032082F04AtanPositive.hi) = N3.frac (1695729331909) 1099511627776 := root129_rup_cert (1695729331909 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082F04AtanValue.lo = N3.frac (1695729331907) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082F04AtanValue.hi = N3.frac (1695729331909) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1695729331907 : Int) * 1099511627776 = (1695729331907 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082F04AtanPositive.lo) = q11EdgeS002G032082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1695729331909 : Int) * 1099511627776 = (1695729331909 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082F04AtanPositive.hi) = q11EdgeS002G032082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082F04 : EV := ⟨⟨((922110182443 : Rat) / 137438953472), ((3688440729907 : Rat) / 549755813888)⟩, ⟨((4244340866169 : Rat) / 2199023255552), ((4244340866247 : Rat) / 2199023255552)⟩, ⟨((1695729331907 : Rat) / 1099511627776), ((1695729331909 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082F04AtU_exact : edge q11EdgeS002G032082F04U q11EdgeS002G032082Y = q11EdgeS002G032082F04 := by
  refine q11Edge082_exact q11EdgeS002G032082F04U q11EdgeS002G032082Y q11EdgeS002G032082F04LogArgument q11EdgeS002G032082F04AtanArgument q11EdgeS002G032082F04LogValue q11EdgeS002G032082F04AtanValue q11EdgeS002G032082F04
    q11EdgeS002G032082F04LogArgument_exact q11EdgeS002G032082F04AtanArgument_exact q11EdgeS002G032082F04LogValue_exact q11EdgeS002G032082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082F04U = N3.frac (34694735981661606348541) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (34694735981661606348541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34694735981661606348541 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082F04LogValue.lo = N3.frac (4244340866169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G032082F04LogValue.hi = N3.frac (4244340866247) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4244340866169 : Int) * (2199023255552 : Int) = (4244340866169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) = N3.frac (4244340866169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4244340866247 : Int) * (2199023255552 : Int) = (4244340866247 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) = N3.frac (4244340866247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082F04AtanValue.lo = N3.frac (1695729331907) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082F04AtanValue.hi = N3.frac (1695729331909) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4244340866169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045317610617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) - (1 : Rat)) = N3.frac (2045317610617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34694735981661606348541 : Int) * (2045317610617 : Int) * (11077386774837786602366660771840000 : Int) = (70961754498999772626243916224059797 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) - (1 : Rat))) = N3.frac (70961754498999772626243916224059797) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1695729331907 : Int) * (8654208417842020783098953728 : Int) = (2624243876755177231539765625 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.lo) = N3.frac (2624243876755177231539765625) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11077386774837786602366660771840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70961754498999772626243916224059797 : Int) * 8654208417842020783098953728 + (2624243876755177231539765625 : Int) * 11077386774837786602366660771840000) * (11077386774837786602366660771840000 : Int) = (74320786661246399482614816224059797 : Int) * 11077386774837786602366660771840000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.lo)) = N3.frac (74320786661246399482614816224059797) (11077386774837786602366660771840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4244340866247 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2045317610695 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) - (1 : Rat)) = N3.frac (2045317610695) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34694735981661606348541 : Int) * (2045317610695 : Int) * (2215477354967557320473332154368000 : Int) = (14192350900341192406562704303849199 : Int) * 5037412290602236045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) - (1 : Rat))) = N3.frac (14192350900341192406562704303849199) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1695729331909 : Int) * (8654208417842020783098953728 : Int) = (2624243876758272352709609375 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.hi) = N3.frac (2624243876758272352709609375) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2215477354967557320473332154368000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14192350900341192406562704303849199 : Int) * 8654208417842020783098953728 + (2624243876758272352709609375 : Int) * 2215477354967557320473332154368000) * (2215477354967557320473332154368000 : Int) = (14864157332791310128856364303849199 : Int) * 2215477354967557320473332154368000 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.hi)) = N3.frac (14864157332791310128856364303849199) (2215477354967557320473332154368000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11077386774837786602366660771840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7376881459544 : Int) * 11077386774837786602366660771840000 ≤ (74320786661246399482614816224059797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1082867039999520114492560189161472 rfl
  have hInt80 : (74320786661246399482614816224059797 : Int) * 1099511627776 < ((7376881459544 : Int)+1) * 11077386774837786602366660771840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9994519734838266487874100582678527 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.lo))) = N3.frac (7376881459544) 1099511627776 := root129_rdn_cert (7376881459544 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2215477354967557320473332154368000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7376881459814 : Int)-1) * 2215477354967557320473332154368000 < (14864157332791310128856364303849199 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221707978428249971849750510567423 rfl
  have hInt84 : (14864157332791310128856364303849199 : Int) * 1099511627776 ≤ (7376881459814 : Int) * 2215477354967557320473332154368000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993769376539307348623581643800576 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.hi))) = N3.frac (7376881459814) 1099511627776 := root129_rup_cert (7376881459814 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082F04.g.lo = N3.frac (922110182443) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7376881459544 : Int) * 137438953472 = (922110182443 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.lo))) = q11EdgeS002G032082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082F04.g.hi = N3.frac (3688440729907) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7376881459814 : Int) * 549755813888 = (3688440729907 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082F04AtanValue.hi))) = q11EdgeS002G032082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082F04.l.lo = N3.frac (4244340866169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4244340866169 : Int) * 2199023255552 = (4244340866169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.lo) = q11EdgeS002G032082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082F04.l.hi = N3.frac (4244340866247) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4244340866247 : Int) * 2199023255552 = (4244340866247 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082F04LogValue.hi) = q11EdgeS002G032082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082F04.a.lo = N3.frac (1695729331907) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1695729331907 : Int) * 1099511627776 = (1695729331907 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082F04AtanValue.lo = q11EdgeS002G032082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082F04.a.hi = N3.frac (1695729331909) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1695729331909 : Int) * 1099511627776 = (1695729331909 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082F04AtanValue.hi = q11EdgeS002G032082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082F04_exact : edge (q11EdgeS002G032082X + frequencyEdge 4) q11EdgeS002G032082Y = q11EdgeS002G032082F04 := by
  rw [q11EdgeS002G032082F04U_exact]
  exact q11EdgeS002G032082F04AtU_exact

end Li2Lean.P0.Q11Data
end
