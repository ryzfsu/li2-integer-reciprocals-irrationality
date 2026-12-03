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
def q11EdgeS002G032082P04U : Rat := ((8248321455999867112291 : Rat) / 5037412290602236045000)
def q11EdgeS002G032082P04LogArgument : Rat := ((69015775807243697952839733249051143203268681 : Rat) / 25375522585510466609490674353897242025000000)
def q11EdgeS002G032082P04AtanArgument : Rat := ((8248321455999867112291 : Rat) / 990438774350000000000)
theorem q11EdgeS002G032082P04U_exact : q11EdgeS002G032082X - pinnedEdge 4 = q11EdgeS002G032082P04U := by
  have hBridge1 : q11EdgeS002G032082X = N3.frac (12026380673951544146041) (5037412290602236045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026380673951544146041 : Int) * 32 - (24 : Int) * 5037412290602236045000) * (5037412290602236045000 : Int) = (8248321455999867112291 : Int) * 5037412290602236045000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G032082X - pinnedEdge 4) = N3.frac (8248321455999867112291) (5037412290602236045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G032082P04U = N3.frac (8248321455999867112291) (5037412290602236045000) := rfl
  have hInt9 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8248321455999867112291 : Int) * 5037412290602236045000 = (8248321455999867112291 : Int) * 5037412290602236045000 := rfl
  have hBridge12 : (q11EdgeS002G032082X - pinnedEdge 4) = q11EdgeS002G032082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G032082P04LogArgument_exact : q11EdgeS002G032082P04U ^ 2 + q11EdgeS002G032082Y ^ 2 = q11EdgeS002G032082P04LogArgument := by
  have hBridge1 : q11EdgeS002G032082P04U = N3.frac (8248321455999867112291) (5037412290602236045000) := rfl
  have hInt2 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8248321455999867112291 : Int) * (8248321455999867112291 : Int) * (25375522585510466609490674353897242025000000 : Int) = (68034806841507767734917233249051143203268681 : Int) * 5037412290602236045000 * 5037412290602236045000 := rfl
  have hBridge6 : (q11EdgeS002G032082P04U * q11EdgeS002G032082P04U) = N3.frac (68034806841507767734917233249051143203268681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04U ^ 2) = (q11EdgeS002G032082P04U * q11EdgeS002G032082P04U) := pow_two q11EdgeS002G032082P04U
  have hBridge8 : (q11EdgeS002G032082P04U ^ 2) = N3.frac (68034806841507767734917233249051143203268681) (25375522585510466609490674353897242025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68034806841507767734917233249051143203268681 : Int) * 1015020903420418664379626974155889681 + (39238758629437208716900000000000000 : Int) * 25375522585510466609490674353897242025000000) * (25375522585510466609490674353897242025000000 : Int) = (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 * 1015020903420418664379626974155889681 := rfl
  have hBridge21 : ((q11EdgeS002G032082P04U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G032082P04LogArgument = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := rfl
  have hInt23 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 = (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 := rfl
  have hBridge26 : ((q11EdgeS002G032082P04U ^ 2) + (q11EdgeS002G032082Y ^ 2)) = q11EdgeS002G032082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G032082P04AtanArgument_exact : q11EdgeS002G032082P04U / q11EdgeS002G032082Y = q11EdgeS002G032082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G032082P04U = N3.frac (8248321455999867112291) (5037412290602236045000) := rfl
  have hBridge2 : q11EdgeS002G032082Y = N3.frac (198087754870000000) (1007482458120447209) := rfl
  have hInt3 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (198087754870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8248321455999867112291 : Int) * 1007482458120447209 * (990438774350000000000 : Int) = (8248321455999867112291 : Int) * 5037412290602236045000 * (198087754870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G032082P04U / q11EdgeS002G032082Y) = N3.frac (8248321455999867112291) (990438774350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G032082P04AtanArgument = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hInt10 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8248321455999867112291 : Int) * 990438774350000000000 = (8248321455999867112291 : Int) * 990438774350000000000 := rfl
  have hBridge13 : (q11EdgeS002G032082P04U / q11EdgeS002G032082Y) = q11EdgeS002G032082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G032082P04LogK : Int := 2
def q11EdgeS002G032082P04LogDown : Rat := ((373803375597 : Rat) / 549755813888)
def q11EdgeS002G032082P04LogUp : Rat := ((747606751195 : Rat) / 1099511627776)
def q11EdgeS002G032082P04LogY : Rat := ((-175952438291 : Rat) / 923559189485)
theorem q11EdgeS002G032082P04LogK_exact : logRed q11EdgeS002G032082P04LogArgument = q11EdgeS002G032082P04LogK := by
  have hBridge1 : q11EdgeS002G032082P04LogArgument = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := rfl
  have hInt2 : (25375522585510466609490674353897242025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5172151188760972190704008245909627011601721 : Int) * 69015775807243697952839733249051143203268681 + (-14067100517114944467463149454414733087302181 : Int) * 25375522585510466609490674353897242025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G032082P04LogArgument.num = (69015775807243697952839733249051143203268681 : Int) ∧ q11EdgeS002G032082P04LogArgument.den = (25375522585510466609490674353897242025000000 : Nat) := N3.canonical hInt2 (5172151188760972190704008245909627011601721) (-14067100517114944467463149454414733087302181) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 69015775807243697952839733249051143203268681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (69015775807243697952839733249051143203268681 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 69015775807243697952839733249051143203268681 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25375522585510466609490674353897242025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25375522585510466609490674353897242025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25375522585510466609490674353897242025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50751045171020933218981348707794484050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69015775807243697952839733249051143203268681 : Int) * 1 * (50751045171020933218981348707794484050000000 : Int) = (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G032082P04LogArgument / pow2z (1 : Int)) = N3.frac (69015775807243697952839733249051143203268681) (50751045171020933218981348707794484050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50751045171020933218981348707794484050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50751045171020933218981348707794484049999999 rfl
  have hInt41 : (4 : Int) * 50751045171020933218981348707794484050000000 < (69015775807243697952839733249051143203268681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4043146737647360982593804915975493409806042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G032082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G032082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G032082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 69015775807243697952839733249051143203268681 : Int) - (Nat.log2 25375522585510466609490674353897242025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G032082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G032082P04LogDown_exact : rdn (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK) = q11EdgeS002G032082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogArgument = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69015775807243697952839733249051143203268681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK) = N3.frac (69015775807243697952839733249051143203268681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (747606751194 : Int) * 101502090342041866437962697415588968100000000 ≤ (69015775807243697952839733249051143203268681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32194748027136623284523179591723378790483456 rfl
  have hInt18 : (69015775807243697952839733249051143203268681 : Int) * 1099511627776 < ((747606751194 : Int)+1) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69307342314905243153439517823865589309516543 rfl
  have hBridge19 : (rdn (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK)) = N3.frac (747606751194) 1099511627776 := root129_rdn_cert (747606751194 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P04LogDown = N3.frac (373803375597) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747606751194 : Int) * 549755813888 = (373803375597 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK)) = q11EdgeS002G032082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P04LogUp_exact : rup (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK) = q11EdgeS002G032082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G032082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G032082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G032082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogArgument = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := rfl
  have hInt10 : (25375522585510466609490674353897242025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101502090342041866437962697415588968100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69015775807243697952839733249051143203268681 : Int) * 1 * (101502090342041866437962697415588968100000000 : Int) = (69015775807243697952839733249051143203268681 : Int) * 25375522585510466609490674353897242025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK) = N3.frac (69015775807243697952839733249051143203268681) (101502090342041866437962697415588968100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101502090342041866437962697415588968100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((747606751195 : Int)-1) * 101502090342041866437962697415588968100000000 < (69015775807243697952839733249051143203268681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32194748027136623284523179591723378790483455 rfl
  have hInt18 : (69015775807243697952839733249051143203268681 : Int) * 1099511627776 ≤ (747606751195 : Int) * 101502090342041866437962697415588968100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69307342314905243153439517823865589309516544 rfl
  have hBridge19 : (rup (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK)) = N3.frac (747606751195) 1099511627776 := root129_rup_cert (747606751195 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G032082P04LogUp = N3.frac (747606751195) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (747606751195 : Int) * 1099511627776 = (747606751195 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G032082P04LogArgument / pow2z q11EdgeS002G032082P04LogK)) = q11EdgeS002G032082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G032082P04LogY_exact : logCoordinate q11EdgeS002G032082P04LogDown = q11EdgeS002G032082P04LogY := by
  have hBridge1 : q11EdgeS002G032082P04LogDown = N3.frac (373803375597) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((373803375597 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-175952438291 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G032082P04LogDown - (1 : Rat)) = N3.frac (-175952438291) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((373803375597 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (923559189485 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G032082P04LogDown + (1 : Rat)) = N3.frac (923559189485) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-175952438291 : Int) * 549755813888 * (923559189485 : Int) = (-175952438291 : Int) * 549755813888 * (923559189485 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G032082P04LogDown - (1 : Rat)) / (q11EdgeS002G032082P04LogDown + (1 : Rat))) = N3.frac (-175952438291) (923559189485) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G032082P04LogDown = ((q11EdgeS002G032082P04LogDown - (1 : Rat)) / (q11EdgeS002G032082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G032082P04LogDown = N3.frac (-175952438291) (923559189485) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt23 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-175952438291 : Int) * 923559189485 = (-175952438291 : Int) * 923559189485 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G032082P04LogDown = q11EdgeS002G032082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G032082P04LogH0 : Rat := ((45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084 : Rat) / 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875)
def q11EdgeS002G032082P04LogH1 : Rat := ((17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689 : Rat) / 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875)
def q11EdgeS002G032082P04LogH2 : Rat := ((12615035538139856457285099145603036961876298682760925413787260233586522144 : Rat) / 61436094279699680284040148526495007621369427784617363527609616105630796875)
def q11EdgeS002G032082P04LogH3 : Rat := ((74120529215934970507290270069674234925677729682143 : Rat) / 504187611511803281684150834470632246756747055333125)
def q11EdgeS002G032082P04LogH4 : Rat := ((9661210686169024947223604 : Rat) / 84443196071736823321957275)
def q11EdgeS002G032082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P04LogP1 : Rat := ((30959260540548163000681 : Rat) / 852961576482190134565225)
def q11EdgeS002G032082P04LogP2 : Rat := ((958475813217542533913243035530795598006463761 : Rat) / 727543450954983090453320107461229793299779300625)
def q11EdgeS002G032082P04LogP3 : Rat := ((29673702423215675983805366690157009619847802195453779936863444821241 : Rat) / 620566608885855356404445944712070784054236644289064278056662788945765625)
def q11EdgeS002G032082P04LogP4 : Rat := ((918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121 : Rat) / 529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625)
def q11EdgeS002G032082P04LogP5 : Rat := ((28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401 : Rat) / 451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625)
def q11EdgeS002G032082P04LogP6 : Rat := ((880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081 : Rat) / 385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625)
theorem q11EdgeS002G032082P04LogH6_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 6 0 = q11EdgeS002G032082P04LogH6 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G032082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G032082P04LogH5_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 5 1 = q11EdgeS002G032082P04LogH5 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 852961576482190134565225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH6)) = q11EdgeS002G032082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 5 0 q11EdgeS002G032082P04LogH6 q11EdgeS002G032082P04LogH5 q11EdgeS002G032082P04LogH6_exact hBridge32
theorem q11EdgeS002G032082P04LogH4_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 4 2 = q11EdgeS002G032082P04LogH4 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH4 = N3.frac (9661210686169024947223604) (84443196071736823321957275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9382577341304091480217475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (1 : Int) * (9382577341304091480217475 : Int) = (30959260540548163000681 : Int) * 852961576482190134565225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH5) = N3.frac (30959260540548163000681) (9382577341304091480217475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9382577341304091480217475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84443196071736823321957275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9382577341304091480217475 + (30959260540548163000681 : Int) * 9) * (84443196071736823321957275 : Int) = (9661210686169024947223604 : Int) * 9 * 9382577341304091480217475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH5)) = N3.frac (9661210686169024947223604) (84443196071736823321957275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84443196071736823321957275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84443196071736823321957275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9661210686169024947223604 : Int) * 84443196071736823321957275 = (9661210686169024947223604 : Int) * 84443196071736823321957275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH5)) = q11EdgeS002G032082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 4 1 q11EdgeS002G032082P04LogH5 q11EdgeS002G032082P04LogH4 q11EdgeS002G032082P04LogH5_exact hBridge32
theorem q11EdgeS002G032082P04LogH3_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 3 3 = q11EdgeS002G032082P04LogH3 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH3 = N3.frac (74120529215934970507290270069674234925677729682143) (504187611511803281684150834470632246756747055333125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH4 = N3.frac (9661210686169024947223604) (84443196071736823321957275) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84443196071736823321957275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72026801644543325954878690638661749536678150761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (9661210686169024947223604 : Int) * (72026801644543325954878690638661749536678150761875 : Int) = (299103938770234936058797061573212198428511274324 : Int) * 852961576482190134565225 * 84443196071736823321957275 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH4) = N3.frac (299103938770234936058797061573212198428511274324) (72026801644543325954878690638661749536678150761875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72026801644543325954878690638661749536678150761875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504187611511803281684150834470632246756747055333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72026801644543325954878690638661749536678150761875 + (299103938770234936058797061573212198428511274324 : Int) * 7) * (504187611511803281684150834470632246756747055333125 : Int) = (74120529215934970507290270069674234925677729682143 : Int) * 7 * 72026801644543325954878690638661749536678150761875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH4)) = N3.frac (74120529215934970507290270069674234925677729682143) (504187611511803281684150834470632246756747055333125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504187611511803281684150834470632246756747055333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504187611511803281684150834470632246756747055333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74120529215934970507290270069674234925677729682143 : Int) * 504187611511803281684150834470632246756747055333125 = (74120529215934970507290270069674234925677729682143 : Int) * 504187611511803281684150834470632246756747055333125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH4)) = q11EdgeS002G032082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 3 2 q11EdgeS002G032082P04LogH4 q11EdgeS002G032082P04LogH3 q11EdgeS002G032082P04LogH4_exact hBridge32
theorem q11EdgeS002G032082P04LogH2_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 2 4 = q11EdgeS002G032082P04LogH2 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH2 = N3.frac (12615035538139856457285099145603036961876298682760925413787260233586522144) (61436094279699680284040148526495007621369427784617363527609616105630796875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH3 = N3.frac (74120529215934970507290270069674234925677729682143) (504187611511803281684150834470632246756747055333125) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504187611511803281684150834470632246756747055333125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (74120529215934970507290270069674234925677729682143 : Int) * (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) = (327816682199920400477069440304035437602413125837452708265337012460362769 : Int) * 852961576482190134565225 * 504187611511803281684150834470632246756747055333125 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH3) = N3.frac (327816682199920400477069440304035437602413125837452708265337012460362769) (61436094279699680284040148526495007621369427784617363527609616105630796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 61436094279699680284040148526495007621369427784617363527609616105630796875 + (327816682199920400477069440304035437602413125837452708265337012460362769 : Int) * 5) * (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) = (12615035538139856457285099145603036961876298682760925413787260233586522144 : Int) * 5 * 61436094279699680284040148526495007621369427784617363527609616105630796875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH3)) = N3.frac (12615035538139856457285099145603036961876298682760925413787260233586522144) (61436094279699680284040148526495007621369427784617363527609616105630796875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12615035538139856457285099145603036961876298682760925413787260233586522144 : Int) * 61436094279699680284040148526495007621369427784617363527609616105630796875 = (12615035538139856457285099145603036961876298682760925413787260233586522144 : Int) * 61436094279699680284040148526495007621369427784617363527609616105630796875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH3)) = q11EdgeS002G032082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 2 3 q11EdgeS002G032082P04LogH3 q11EdgeS002G032082P04LogH2 q11EdgeS002G032082P04LogH3_exact hBridge32
theorem q11EdgeS002G032082P04LogH1_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 1 5 = q11EdgeS002G032082P04LogH1 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH1 = N3.frac (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689) (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH2 = N3.frac (12615035538139856457285099145603036961876298682760925413787260233586522144) (61436094279699680284040148526495007621369427784617363527609616105630796875) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61436094279699680284040148526495007621369427784617363527609616105630796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (12615035538139856457285099145603036961876298682760925413787260233586522144 : Int) * (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) = (390552171953546018753574962845123830768340728238742962102823134264944453826788010717093893580064 : Int) * 852961576482190134565225 * 61436094279699680284040148526495007621369427784617363527609616105630796875 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH2) = N3.frac (390552171953546018753574962845123830768340728238742962102823134264944453826788010717093893580064) (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 + (390552171953546018753574962845123830768340728238742962102823134264944453826788010717093893580064 : Int) * 3) * (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) = (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689 : Int) * 3 * 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH2)) = N3.frac (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689) (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689 : Int) * 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 = (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689 : Int) * 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH2)) = q11EdgeS002G032082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 1 4 q11EdgeS002G032082P04LogH2 q11EdgeS002G032082P04LogH1 q11EdgeS002G032082P04LogH2_exact hBridge32
theorem q11EdgeS002G032082P04LogH0_exact : hsum (q11EdgeS002G032082P04LogY ^ 2) 0 6 = q11EdgeS002G032082P04LogH0 := by
  have hBridge1 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt2 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge6 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge8 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G032082P04LogH0 = N3.frac (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084) (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G032082P04LogH1 = N3.frac (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689) (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875) := rfl
  have hInt19 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30959260540548163000681 : Int) * (17858094781860580241973992109376786672359141270756310055846597182224601042557352131713160031470689 : Int) * (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) = (552873409109425316488919469411728360199002867191177281548254918831449365873320009200618437087573497868339789275738539209 : Int) * 852961576482190134565225 * 52402627829721102669661251439594988524772401627552701281231322143878969766191692362988198413671875 := rfl
  have hBridge23 : ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH1) = N3.frac (552873409109425316488919469411728360199002867191177281548254918831449365873320009200618437087573497868339789275738539209) (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 + (552873409109425316488919469411728360199002867191177281548254918831449365873320009200618437087573497868339789275738539209 : Int) * 1) * (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) = (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084 : Int) * 1 * 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH1)) = N3.frac (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084) (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084 : Int) * 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 = (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084 : Int) * 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G032082P04LogY ^ 2) * q11EdgeS002G032082P04LogH1)) = q11EdgeS002G032082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 0 5 q11EdgeS002G032082P04LogH1 q11EdgeS002G032082P04LogH0 q11EdgeS002G032082P04LogH1_exact hBridge32
theorem q11EdgeS002G032082P04LogP0_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P04LogP0 := by
  have hBridge1 : q11EdgeS002G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G032082P04LogP1_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P04LogP1 := by
  have hBridge1 : q11EdgeS002G032082P04LogP1 = N3.frac (30959260540548163000681) (852961576482190134565225) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30959260540548163000681 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 1 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP0 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30959260540548163000681 : Int) * 852961576482190134565225 = (30959260540548163000681 : Int) * 852961576482190134565225 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP0 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 0 q11EdgeS002G032082P04LogP0 q11EdgeS002G032082P04LogP1 q11EdgeS002G032082P04LogP0_exact hBridge19
theorem q11EdgeS002G032082P04LogP2_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P04LogP2 := by
  have hBridge1 : q11EdgeS002G032082P04LogP2 = N3.frac (958475813217542533913243035530795598006463761) (727543450954983090453320107461229793299779300625) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP1 = N3.frac (30959260540548163000681) (852961576482190134565225) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (727543450954983090453320107461229793299779300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30959260540548163000681 : Int) * (30959260540548163000681 : Int) * (727543450954983090453320107461229793299779300625 : Int) = (958475813217542533913243035530795598006463761 : Int) * 852961576482190134565225 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP1 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (958475813217542533913243035530795598006463761) (727543450954983090453320107461229793299779300625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (727543450954983090453320107461229793299779300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (727543450954983090453320107461229793299779300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (958475813217542533913243035530795598006463761 : Int) * 727543450954983090453320107461229793299779300625 = (958475813217542533913243035530795598006463761 : Int) * 727543450954983090453320107461229793299779300625 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP1 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 1 q11EdgeS002G032082P04LogP1 q11EdgeS002G032082P04LogP2 q11EdgeS002G032082P04LogP1_exact hBridge19
theorem q11EdgeS002G032082P04LogP3_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P04LogP3 := by
  have hBridge1 : q11EdgeS002G032082P04LogP3 = N3.frac (29673702423215675983805366690157009619847802195453779936863444821241) (620566608885855356404445944712070784054236644289064278056662788945765625) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP2 = N3.frac (958475813217542533913243035530795598006463761) (727543450954983090453320107461229793299779300625) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (727543450954983090453320107461229793299779300625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (620566608885855356404445944712070784054236644289064278056662788945765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (958475813217542533913243035530795598006463761 : Int) * (30959260540548163000681 : Int) * (620566608885855356404445944712070784054236644289064278056662788945765625 : Int) = (29673702423215675983805366690157009619847802195453779936863444821241 : Int) * 727543450954983090453320107461229793299779300625 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP2 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (29673702423215675983805366690157009619847802195453779936863444821241) (620566608885855356404445944712070784054236644289064278056662788945765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (620566608885855356404445944712070784054236644289064278056662788945765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (620566608885855356404445944712070784054236644289064278056662788945765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29673702423215675983805366690157009619847802195453779936863444821241 : Int) * 620566608885855356404445944712070784054236644289064278056662788945765625 = (29673702423215675983805366690157009619847802195453779936863444821241 : Int) * 620566608885855356404445944712070784054236644289064278056662788945765625 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP2 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 2 q11EdgeS002G032082P04LogP2 q11EdgeS002G032082P04LogP3 q11EdgeS002G032082P04LogP2_exact hBridge19
theorem q11EdgeS002G032082P04LogP4_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P04LogP4 := by
  have hBridge1 : q11EdgeS002G032082P04LogP4 = N3.frac (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121) (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP3 = N3.frac (29673702423215675983805366690157009619847802195453779936863444821241) (620566608885855356404445944712070784054236644289064278056662788945765625) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (620566608885855356404445944712070784054236644289064278056662788945765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29673702423215675983805366690157009619847802195453779936863444821241 : Int) * (30959260540548163000681 : Int) * (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 : Int) = (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121 : Int) * 620566608885855356404445944712070784054236644289064278056662788945765625 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP3 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121) (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121 : Int) * 529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 = (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121 : Int) * 529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP3 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 3 q11EdgeS002G032082P04LogP3 q11EdgeS002G032082P04LogP4 q11EdgeS002G032082P04LogP3_exact hBridge19
theorem q11EdgeS002G032082P04LogP5_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P04LogP5 := by
  have hBridge1 : q11EdgeS002G032082P04LogP5 = N3.frac (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401) (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP4 = N3.frac (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121) (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918675884523029483156476133955328890894102454895679130939163022289348745770689936206265121 : Int) * (30959260540548163000681 : Int) * (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 : Int) = (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401 : Int) * 529319473027485885552133852925201904290630319470229305871023455998777472385774670333214125390625 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP4 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401) (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401 : Int) * 451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 = (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401 : Int) * 451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP4 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 4 q11EdgeS002G032082P04LogP4 q11EdgeS002G032082P04LogP5 q11EdgeS002G032082P04LogP4_exact hBridge19
theorem q11EdgeS002G032082P04LogP6_exact : (q11EdgeS002G032082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P04LogP6 := by
  have hBridge1 : q11EdgeS002G032082P04LogP6 = N3.frac (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081) (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625) := rfl
  have hBridge2 : q11EdgeS002G032082P04LogP5 = N3.frac (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401) (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625) := rfl
  have hBridge3 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hInt4 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge8 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge10 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge9.trans hBridge8
  have hInt11 : (451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28441526061267007528656301907350654359626666648611691593668186827826736995193779125272686264724100094079189547401 : Int) * (30959260540548163000681 : Int) * (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 : Int) = (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081 : Int) * 451489172176246480185421125333485222591081454555311728859618420092920033295609688951085750349676947436889225117666015625 * 852961576482190134565225 := rfl
  have hBridge15 : (q11EdgeS002G032082P04LogP5 * (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081) (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081 : Int) * 385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 = (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081 : Int) * 385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 := rfl
  have hBridge19 : (q11EdgeS002G032082P04LogP5 * (q11EdgeS002G032082P04LogY ^ 2)) = q11EdgeS002G032082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04LogY ^ 2) 5 q11EdgeS002G032082P04LogP5 q11EdgeS002G032082P04LogP6 q11EdgeS002G032082P04LogP5_exact hBridge19
def q11EdgeS002G032082P04LogPositive : QI := ⟨((550058224041 : Rat) / 549755813888), ((137514556259 : Rat) / 137438953472)⟩
theorem q11EdgeS002G032082P04LogPositive_exact : logPos q11EdgeS002G032082P04LogArgument q11EdgeS002G032082P04LogK = q11EdgeS002G032082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G032082P04LogArgument q11EdgeS002G032082P04LogK q11EdgeS002G032082P04LogDown q11EdgeS002G032082P04LogUp q11EdgeS002G032082P04LogY q11EdgeS002G032082P04LogH0 q11EdgeS002G032082P04LogP6 q11EdgeS002G032082P04LogPositive
    q11EdgeS002G032082P04LogDown_exact q11EdgeS002G032082P04LogUp_exact q11EdgeS002G032082P04LogY_exact q11EdgeS002G032082P04LogH0_exact q11EdgeS002G032082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04LogDown = N3.frac (373803375597) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G032082P04LogUp = N3.frac (747606751195) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G032082P04LogY = N3.frac (-175952438291) (923559189485) := rfl
  have hBridge7 : q11EdgeS002G032082P04LogH0 = N3.frac (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084) (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875) := rfl
  have hBridge8 : q11EdgeS002G032082P04LogP6 = N3.frac (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081) (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (373803375597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373803375596 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G032082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (923559189485 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923559189484 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-175952438291 : Int) * 1 < (0 : Int) * 923559189485 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 175952438290 rfl
  have hBridge16 : q11EdgeS002G032082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G032082P04LogY) = N3.frac (175952438291) (923559189485) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-175952438291) (923559189485))
  have hInt18 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-175952438291 : Int) * (45250301454557826854845610877426765396716066868167038438650478508030532662138679215358107721705591294120373075924674086084 : Int) * (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) = (-7961900874332233570368284962242631303337417889669390463156873309001864046178815906724541748369933653448381774767534074895981831842444 : Int) * 923559189485 * 44697428045448401538356691408015037036517064000975861157102223589199083296265359206157489284618017796252033286648935546875 := rfl
  have hBridge22 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0) = N3.frac (-7961900874332233570368284962242631303337417889669390463156873309001864046178815906724541748369933653448381774767534074895981831842444) (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7961900874332233570368284962242631303337417889669390463156873309001864046178815906724541748369933653448381774767534074895981831842444 : Int) * (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) = (-15923801748664467140736569924485262606674835779338780926313746618003728092357631813449083496739867306896763549535068149791963663684888 : Int) * 1 * 41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) = N3.frac (-15923801748664467140736569924485262606674835779338780926313746618003728092357631813449083496739867306896763549535068149791963663684888) (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355665337028461105741580464358256402116091229985202319849362864531206121256438529572312885354192047759135080800549559992694335347032399850168123018798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175952438291 : Int) * (880528615501555880855502952758221506008622828250739817427509900998848568883650958587776808055646641134876796816180081800479902444780081 : Int) * (355665337028461105741580464358256402116091229985202319849362864531206121256438529572312885354192047759135080800549559992694335347032399850168123018798828125 : Int) = (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 923559189485 * 385102916064090172189815904529098555067788330756703650135369498462704283159946938971703111875936344020616911376483914746799879108597617431640625 := rfl
  have hBridge32 : ((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) = N3.frac (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571) (355665337028461105741580464358256402116091229985202319849362864531206121256438529572312885354192047759135080800549559992694335347032399850168123018798828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (923559189485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-175952438291 : Int) * (-175952438291 : Int) * (852961576482190134565225 : Int) = (30959260540548163000681 : Int) * 923559189485 * 923559189485 := rfl
  have hBridge37 : (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) = N3.frac (30959260540548163000681) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G032082P04LogY ^ 2) = (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogY) := pow_two q11EdgeS002G032082P04LogY
  have hBridge39 : (q11EdgeS002G032082P04LogY ^ 2) = N3.frac (30959260540548163000681) (852961576482190134565225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 852961576482190134565225 - (30959260540548163000681 : Int) * 1) * (852961576482190134565225 : Int) = (822002315941641971564544 : Int) * 1 * 852961576482190134565225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2)) = N3.frac (822002315941641971564544) (852961576482190134565225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (355665337028461105741580464358256402116091229985202319849362864531206121256438529572312885354192047759135080800549559992694335347032399850168123018798828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (852961576482190134565225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (342756038253575538290311060491186872298345977478069313173269738538406005220840649234013991578840972227473560868107304300081937717091976671028838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (822002315941641971564544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 852961576482190134565225 * (342756038253575538290311060491186872298345977478069313173269738538406005220840649234013991578840972227473560868107304300081937717091976671028838400000000000 : Int) = (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 355665337028461105741580464358256402116091229985202319849362864531206121256438529572312885354192047759135080800549559992694335347032399850168123018798828125 * (822002315941641971564544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))) = N3.frac (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571) (342756038253575538290311060491186872298345977478069313173269738538406005220840649234013991578840972227473560868107304300081937717091976671028838400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (342756038253575538290311060491186872298345977478069313173269738538406005220840649234013991578840972227473560868107304300081937717091976671028838400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * (171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 : Int) = (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 1 * 342756038253575538290311060491186872298345977478069313173269738538406005220840649234013991578840972227473560868107304300081937717091976671028838400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2)))) = N3.frac (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571) (171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G032082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G032082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G032082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G032082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((747606751195 : Int) * 549755813888 - (373803375597 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (747606751194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (373803375597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (747606751194 : Int) = (1 : Int) * 1099511627776 * (373803375597 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) / q11EdgeS002G032082P04LogDown) = N3.frac (1) (747606751194) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15923801748664467140736569924485262606674835779338780926313746618003728092357631813449083496739867306896763549535068149791963663684888 : Int) * 171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 - (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375) * (1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000 : Int) = (-436313398222470976135889151580466211082239749197742716520711561217496246646689703569218166422309118005776481716469328678653532262826089390215503558494292071 : Int) * 41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 * 171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) = N3.frac (-436313398222470976135889151580466211082239749197742716520711561217496246646689703569218166422309118005776481716469328678653532262826089390215503558494292071) (1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G032082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-436313398222470976135889151580466211082239749197742716520711561217496246646689703569218166422309118005776481716469328678653532262826089390215503558494292071 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000) * (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Int) = (55259624995650511818098195800712226605121214545127709141630284930257187068829473798868803125425144355908839827188134828473287345791384208473664330451668529164033301 : Int) * 1131094926236799276358026499620916678584541725677628733471790137176739817228774142472246172210175208350662750864754104190270394466403523014395166720000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogK : Rat) * L2.lo)) = N3.frac (55259624995650511818098195800712226605121214545127709141630284930257187068829473798868803125425144355908839827188134828473287345791384208473664330451668529164033301) (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15923801748664467140736569924485262606674835779338780926313746618003728092357631813449083496739867306896763549535068149791963663684888 : Int) * 171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 + (154931156882497177140716031582959257778891293901682189201010542221291422078554258049698795326292117318385831799686671113342272209100867237218481571 : Int) * 41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375) * (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) = (-2181566980886898526434632066615072970935887732581888185092533318820785446628214660661509800831425098493602665568881744613947367833540481150420280136051676669 : Int) * 41280720417718433468153533055612631038137955976113137579303223869331952969403837275921193824964388993733833733000731585409880224609375 * 171378019126787769145155530245593436149172988739034656586634869269203002610420324617006995789420486113736780434053652150040968858545988335514419200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) = N3.frac (-2181566980886898526434632066615072970935887732581888185092533318820785446628214660661509800831425098493602665568881744613947367833540481150420280136051676669) (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747606751194 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2181566980886898526434632066615072970935887732581888185092533318820785446628214660661509800831425098493602665568881744613947367833540481150420280136051676669 : Int) * 747606751194 + (1 : Int) * 5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000) * (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) = (-2181566980879333754417590141039304596238044054734279990973975721675225725967472375205663419190166975581538699740926153581971272341128335387434705736051676669 : Int) * 5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 * 747606751194 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) / q11EdgeS002G032082P04LogDown)) = N3.frac (-2181566980879333754417590141039304596238044054734279990973975721675225725967472375205663419190166975581538699740926153581971272341128335387434705736051676669) (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G032082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2181566980879333754417590141039304596238044054734279990973975721675225725967472375205663419190166975581538699740926153581971272341128335387434705736051676669 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000) * (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Int) = (55259625095582358754359588048030531799815891852262892329280944126243825687976876572425393077511729862471986024097531721977223053619994097199694760149752698267001579 : Int) * 5655474631183996381790132498104583392922708628388143667358950685883699086143870712361230861050876041753313754323770520951351972332017615071975833600000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) / q11EdgeS002G032082P04LogDown)) + ((q11EdgeS002G032082P04LogK : Rat) * L2.hi)) = N3.frac (55259625095582358754359588048030531799815891852262892329280944126243825687976876572425393077511729862471986024097531721977223053619994097199694760149752698267001579) (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1100116448082 : Int) * 55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 ≤ (55259624995650511818098195800712226605121214545127709141630284930257187068829473798868803125425144355908839827188134828473287345791384208473664330451668529164033301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1247441225256968061470713155341675457999925455144311169075513450691577815010755603301089483554290189140180597045229167910821693471457064715581796337983295980568576 rfl
  have hInt115 : (55259624995650511818098195800712226605121214545127709141630284930257187068829473798868803125425144355908839827188134828473287345791384208473664330451668529164033301 : Int) * 1099511627776 < ((1100116448082 : Int)+1) * 55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53981803219899246604448549521460896738510900993958654332476739341141421073112981822101555643895671156107024035022842325754724911333402457471682203662016704019431423 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogK : Rat) * L2.lo))) = N3.frac (1100116448082) 1099511627776 := root129_rdn_cert (1100116448082 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1100116450072 : Int)-1) * 55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 < (55259625095582358754359588048030531799815891852262892329280944126243825687976876572425393077511729862471986024097531721977223053619994097199694760149752698267001579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26507931360387907221033764415326821889219684123070682400337144980282534172800363547927409000635580788164966180601098644224229913053816094496742795399080393052258303 rfl
  have hInt119 : (55259625095582358754359588048030531799815891852262892329280944126243825687976876572425393077511729862471986024097531721977223053619994097199694760149752698267001579 : Int) * 1099511627776 ≤ (1100116450072 : Int) * 55229244445156214665919262676802572196510826449102965501552252791832998888123737425402645127449961345247204632068071493665546604804859522187264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28721313084768307444885498261475750307291142326032283101215107811550464715323373877475236126814380557082238451466972849441316691751043427690521204600919606947741696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) / q11EdgeS002G032082P04LogDown)) + ((q11EdgeS002G032082P04LogK : Rat) * L2.hi))) = N3.frac (1100116450072) 1099511627776 := root129_rup_cert (1100116450072 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G032082P04LogPositive.lo = N3.frac (550058224041) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G032082P04LogPositive.hi = N3.frac (137514556259) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1100116448082 : Int) * 549755813888 = (550058224041 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogK : Rat) * L2.lo))) = q11EdgeS002G032082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1100116450072 : Int) * 137438953472 = (137514556259 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G032082P04LogY * q11EdgeS002G032082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G032082P04LogY) * q11EdgeS002G032082P04LogP6) / ((1 : Rat) - (q11EdgeS002G032082P04LogY ^ 2))))) + ((q11EdgeS002G032082P04LogUp - q11EdgeS002G032082P04LogDown) / q11EdgeS002G032082P04LogDown)) + ((q11EdgeS002G032082P04LogK : Rat) * L2.hi))) = q11EdgeS002G032082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G032082P04LogValue : QI := ⟨((550058224041 : Rat) / 549755813888), ((137514556259 : Rat) / 137438953472)⟩
theorem q11EdgeS002G032082P04LogValue_exact : logI q11EdgeS002G032082P04LogArgument = q11EdgeS002G032082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G032082P04LogArgument q11EdgeS002G032082P04LogK q11EdgeS002G032082P04LogPositive q11EdgeS002G032082P04LogValue q11EdgeS002G032082P04LogK_exact q11EdgeS002G032082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04LogArgument = N3.frac (69015775807243697952839733249051143203268681) (25375522585510466609490674353897242025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25375522585510466609490674353897242025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25375522585510466609490674353897242024999999 rfl
  have hInt7 : (0 : Int) * 25375522585510466609490674353897242025000000 < (69015775807243697952839733249051143203268681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69015775807243697952839733249051143203268680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G032082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P04LogPositive.lo = N3.frac (550058224041) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G032082P04LogPositive.hi = N3.frac (137514556259) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G032082P04LogValue.lo = N3.frac (550058224041) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G032082P04LogValue.hi = N3.frac (137514556259) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (550058224041 : Int) * 549755813888 = (550058224041 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G032082P04LogPositive.lo = q11EdgeS002G032082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (137514556259 : Int) * 137438953472 = (137514556259 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G032082P04LogPositive.hi = q11EdgeS002G032082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G032082P04AtanMagnitude : Rat := ((8248321455999867112291 : Rat) / 990438774350000000000)
def q11EdgeS002G032082P04AtanReduced : Rat := ((990438774350000000000 : Rat) / 8248321455999867112291)
def q11EdgeS002G032082P04AtanRatio : Rat := ((990438774350000000000 : Rat) / 8248321455999867112291)
def q11EdgeS002G032082P04AtanDown : Rat := ((132026734749 : Rat) / 1099511627776)
def q11EdgeS002G032082P04AtanUp : Rat := ((66013367375 : Rat) / 549755813888)
def q11EdgeS002G032082P04AtanIndex : Nat := 0
theorem q11EdgeS002G032082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G032082P04AtanArgument = q11EdgeS002G032082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G032082P04AtanArgument = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (0 : Int) * 990438774350000000000 ≤ (8248321455999867112291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8248321455999867112291 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G032082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G032082P04AtanMagnitude = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8248321455999867112291 : Int) * 990438774350000000000 = (8248321455999867112291 : Int) * 990438774350000000000 := rfl
  have hBridge11 : q11EdgeS002G032082P04AtanArgument = q11EdgeS002G032082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G032082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G032082P04AtanMagnitude = q11EdgeS002G032082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G032082P04AtanMagnitude = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt5 : (1 : Int) * 990438774350000000000 < (8248321455999867112291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7257882681649867112290 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (990438774350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 990438774350000000000 * (8248321455999867112291 : Int) = (990438774350000000000 : Int) * 1 * (8248321455999867112291 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G032082P04AtanMagnitude) = N3.frac (990438774350000000000) (8248321455999867112291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G032082P04AtanReduced = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hInt14 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (990438774350000000000 : Int) * 8248321455999867112291 = (990438774350000000000 : Int) * 8248321455999867112291 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G032082P04AtanMagnitude) = q11EdgeS002G032082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G032082P04AtanIndex_exact : atIdx q11EdgeS002G032082P04AtanReduced = q11EdgeS002G032082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G032082P04AtanReduced = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8248321455999867112291 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8248321455999867112290 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (990438774350000000000 : Int) * 8 < (1 : Int) * 8248321455999867112291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324811261199867112290 rfl
  have hBridge13 : q11EdgeS002G032082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G032082P04AtanIndex]
theorem q11EdgeS002G032082P04AtanRatio_exact : (q11EdgeS002G032082P04AtanReduced - (q11EdgeS002G032082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G032082P04AtanReduced * ((q11EdgeS002G032082P04AtanIndex : Rat) / 4)) = q11EdgeS002G032082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G032082P04AtanReduced = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G032082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G032082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G032082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((990438774350000000000 : Int) * 1 - (0 : Int) * 8248321455999867112291) * (8248321455999867112291 : Int) = (990438774350000000000 : Int) * 8248321455999867112291 * 1 := rfl
  have hBridge16 : (q11EdgeS002G032082P04AtanReduced - ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (990438774350000000000) (8248321455999867112291) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (990438774350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8248321455999867112291 * 1 := rfl
  have hBridge22 : (q11EdgeS002G032082P04AtanReduced * ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G032082P04AtanReduced * ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (990438774350000000000 : Int) * 1 * (8248321455999867112291 : Int) = (990438774350000000000 : Int) * 8248321455999867112291 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P04AtanReduced - ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P04AtanReduced * ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (990438774350000000000) (8248321455999867112291) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G032082P04AtanRatio = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hInt35 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8248321455999867112291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (990438774350000000000 : Int) * 8248321455999867112291 = (990438774350000000000 : Int) * 8248321455999867112291 := rfl
  have hBridge38 : ((q11EdgeS002G032082P04AtanReduced - ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G032082P04AtanReduced * ((q11EdgeS002G032082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G032082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G032082P04AtanDown_exact : rdn q11EdgeS002G032082P04AtanRatio = q11EdgeS002G032082P04AtanDown := by
  have hBridge1 : q11EdgeS002G032082P04AtanRatio = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hInt2 : 0 < (8248321455999867112291 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (132026734749 : Int) * 8248321455999867112291 ≤ (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2254926531907545300041 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 < ((132026734749 : Int)+1) * 8248321455999867112291 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5993394924092321812249 rfl
  have hBridge5 : (rdn q11EdgeS002G032082P04AtanRatio) = N3.frac (132026734749) 1099511627776 := root129_rdn_cert (132026734749 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132026734749 : Int) * 1099511627776 = (132026734749 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G032082P04AtanRatio) = q11EdgeS002G032082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G032082P04AtanUp_exact : rup q11EdgeS002G032082P04AtanRatio = q11EdgeS002G032082P04AtanUp := by
  have hBridge1 : q11EdgeS002G032082P04AtanRatio = N3.frac (990438774350000000000) (8248321455999867112291) := rfl
  have hInt2 : 0 < (8248321455999867112291 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((132026734750 : Int)-1) * 8248321455999867112291 < (990438774350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2254926531907545300040 rfl
  have hInt4 : (990438774350000000000 : Int) * 1099511627776 ≤ (132026734750 : Int) * 8248321455999867112291 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5993394924092321812250 rfl
  have hBridge5 : (rup q11EdgeS002G032082P04AtanRatio) = N3.frac (132026734750) 1099511627776 := root129_rup_cert (132026734750 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G032082P04AtanUp = N3.frac (66013367375) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (132026734750 : Int) * 549755813888 = (66013367375 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G032082P04AtanRatio) = q11EdgeS002G032082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G032082P04AtanH0 : Rat := ((141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931 : Rat) / (55 * 2 ^ 400))
def q11EdgeS002G032082P04AtanH1 : Rat := ((116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247 : Rat) / (165 * 2 ^ 320))
def q11EdgeS002G032082P04AtanH2 : Rat := ((19237371171559351043027888370020327122691807604793701188726385952578871811 : Rat) / (55 * 2 ^ 240))
def q11EdgeS002G032082P04AtanH3 : Rat := ((15898354905266407219814452981804494339118037529015 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G032082P04AtanH4 : Rat := ((13141304487564575684930927 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G032082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G032082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G032082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G032082P04AtanP1 : Rat := ((17431058688482804093001 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G032082P04AtanP2 : Rat := ((303841807001331854304047181877594518257186001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G032082P04AtanP3 : Rat := ((5296284369854880914582774740745635057738018766753836910463359279001 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G032082P04AtanP4 : Rat := ((92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G032082P04AtanP5 : Rat := ((1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G032082P04AtanP6 : Rat := ((28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G032082P04AtanH6_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 6 0 = q11EdgeS002G032082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G032082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G032082P04AtanH5_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 5 1 = q11EdgeS002G032082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17431058688482804093001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH6)) = q11EdgeS002G032082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 5 0 q11EdgeS002G032082P04AtanH6 q11EdgeS002G032082P04AtanH5 q11EdgeS002G032082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_61a455e2c566b32a : q11EdgeS002G032082P04AtanH4 = N3.frac (13141304487564575684930927) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanH4_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 4 2 = q11EdgeS002G032082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH4 = N3.frac (13141304487564575684930927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61a455e2c566b32a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17431058688482804093001 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17431058688482804093001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH5) = N3.frac (-17431058688482804093001) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17431058688482804093001 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141304487564575684930927 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH5)) = N3.frac (13141304487564575684930927) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141304487564575684930927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141304487564575684930927 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH5)) = q11EdgeS002G032082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 4 1 q11EdgeS002G032082P04AtanH5 q11EdgeS002G032082P04AtanH4 q11EdgeS002G032082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4658c8e90c8ac34f : q11EdgeS002G032082P04AtanH3 = N3.frac (15898354905266407219814452981804494339118037529015) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanH3_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 3 3 = q11EdgeS002G032082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH3 = N3.frac (15898354905266407219814452981804494339118037529015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4658c8e90c8ac34f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH4 = N3.frac (13141304487564575684930927) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_61a455e2c566b32a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17431058688482804093001 : Int) * (13141304487564575684930927 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25451872196217840060868596867802696728174349103 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH4) = N3.frac (-25451872196217840060868596867802696728174349103) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25451872196217840060868596867802696728174349103 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15898354905266407219814452981804494339118037529015 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH4)) = N3.frac (15898354905266407219814452981804494339118037529015) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15898354905266407219814452981804494339118037529015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15898354905266407219814452981804494339118037529015 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH4)) = q11EdgeS002G032082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 3 2 q11EdgeS002G032082P04AtanH4 q11EdgeS002G032082P04AtanH3 q11EdgeS002G032082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_780a7f0e2563f6a1 : q11EdgeS002G032082P04AtanH2 = N3.frac (19237371171559351043027888370020327122691807604793701188726385952578871811) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanH2_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 2 4 = q11EdgeS002G032082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH2 = N3.frac (19237371171559351043027888370020327122691807604793701188726385952578871811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_780a7f0e2563f6a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH3 = N3.frac (15898354905266407219814452981804494339118037529015) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4658c8e90c8ac34f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17431058688482804093001 : Int) * (15898354905266407219814452981804494339118037529015 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-39589308200575316477676827630355310282103052167621470122256452327989145 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH3) = N3.frac (-39589308200575316477676827630355310282103052167621470122256452327989145) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-39589308200575316477676827630355310282103052167621470122256452327989145 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19237371171559351043027888370020327122691807604793701188726385952578871811 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH3)) = N3.frac (19237371171559351043027888370020327122691807604793701188726385952578871811) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19237371171559351043027888370020327122691807604793701188726385952578871811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19237371171559351043027888370020327122691807604793701188726385952578871811 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH3)) = q11EdgeS002G032082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 2 3 q11EdgeS002G032082P04AtanH3 q11EdgeS002G032082P04AtanH2 q11EdgeS002G032082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f8ac6b1501c507d : q11EdgeS002G032082P04AtanH1 = N3.frac (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanH1_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 1 5 = q11EdgeS002G032082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH1 = N3.frac (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f8ac6b1501c507d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH2 = N3.frac (19237371171559351043027888370020327122691807604793701188726385952578871811) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_780a7f0e2563f6a1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17431058688482804093001 : Int) * (19237371171559351043027888370020327122691807604793701188726385952578871811 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-335327745903578246046421432645706224797835015212368253769710614675681957782561353569625701294811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH2) = N3.frac (-335327745903578246046421432645706224797835015212368253769710614675681957782561353569625701294811) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-335327745903578246046421432645706224797835015212368253769710614675681957782561353569625701294811 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH2)) = N3.frac (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH2)) = q11EdgeS002G032082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 1 4 q11EdgeS002G032082P04AtanH2 q11EdgeS002G032082P04AtanH1 q11EdgeS002G032082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_96f0762a9ea5b75f : q11EdgeS002G032082P04AtanH0 = N3.frac (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanH0_exact : hsum (-q11EdgeS002G032082P04AtanDown ^ 2) 0 6 = q11EdgeS002G032082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge8 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (-17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G032082P04AtanH0 = N3.frac (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f0762a9ea5b75f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G032082P04AtanH1 = N3.frac (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f8ac6b1501c507d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17431058688482804093001 : Int) * (116473303737939319793586929541388247628755243683978797585778156586195039044587546190554037677627247 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-676750997699167947758279863717125697821329311609992570152945959615245215862684205568355377943584800639832379805866532749 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH1) = N3.frac (-676750997699167947758279863717125697821329311609992570152945959615245215862684205568355377943584800639832379805866532749) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-676750997699167947758279863717125697821329311609992570152945959615245215862684205568355377943584800639832379805866532749 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH1)) = N3.frac (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G032082P04AtanDown ^ 2)) * q11EdgeS002G032082P04AtanH1)) = q11EdgeS002G032082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G032082P04AtanDown ^ 2) 0 5 q11EdgeS002G032082P04AtanH1 q11EdgeS002G032082P04AtanH0 q11EdgeS002G032082P04AtanH1_exact hBridge33
theorem q11EdgeS002G032082P04AtanP0_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G032082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G032082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac0036460abc520e : q11EdgeS002G032082P04AtanP1 = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP1_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G032082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP1 = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac0036460abc520e
  have hBridge2 : q11EdgeS002G032082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP0 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17431058688482804093001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17431058688482804093001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP0 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 0 q11EdgeS002G032082P04AtanP0 q11EdgeS002G032082P04AtanP1 q11EdgeS002G032082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e242e17ef59f804b : q11EdgeS002G032082P04AtanP2 = N3.frac (303841807001331854304047181877594518257186001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP2_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G032082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP2 = N3.frac (303841807001331854304047181877594518257186001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e242e17ef59f804b
  have hBridge2 : q11EdgeS002G032082P04AtanP1 = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ac0036460abc520e
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17431058688482804093001 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (303841807001331854304047181877594518257186001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP1 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (303841807001331854304047181877594518257186001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303841807001331854304047181877594518257186001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (303841807001331854304047181877594518257186001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP1 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 1 q11EdgeS002G032082P04AtanP1 q11EdgeS002G032082P04AtanP2 q11EdgeS002G032082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1eb5cd09dc16ea07 : q11EdgeS002G032082P04AtanP3 = N3.frac (5296284369854880914582774740745635057738018766753836910463359279001) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP3_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G032082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP3 = N3.frac (5296284369854880914582774740745635057738018766753836910463359279001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eb5cd09dc16ea07
  have hBridge2 : q11EdgeS002G032082P04AtanP2 = N3.frac (303841807001331854304047181877594518257186001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e242e17ef59f804b
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303841807001331854304047181877594518257186001 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5296284369854880914582774740745635057738018766753836910463359279001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP2 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (5296284369854880914582774740745635057738018766753836910463359279001) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5296284369854880914582774740745635057738018766753836910463359279001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5296284369854880914582774740745635057738018766753836910463359279001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP2 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 2 q11EdgeS002G032082P04AtanP2 q11EdgeS002G032082P04AtanP3 q11EdgeS002G032082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c2585e200cfabb68 : q11EdgeS002G032082P04AtanP4 = N3.frac (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP4_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G032082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP4 = N3.frac (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2585e200cfabb68
  have hBridge2 : q11EdgeS002G032082P04AtanP3 = N3.frac (5296284369854880914582774740745635057738018766753836910463359279001) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1eb5cd09dc16ea07
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5296284369854880914582774740745635057738018766753836910463359279001 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP3 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP3 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 3 q11EdgeS002G032082P04AtanP3 q11EdgeS002G032082P04AtanP4 q11EdgeS002G032082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2f85dc8a5ca62b0f : q11EdgeS002G032082P04AtanP5 = N3.frac (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP5_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G032082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP5 = N3.frac (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f85dc8a5ca62b0f
  have hBridge2 : q11EdgeS002G032082P04AtanP4 = N3.frac (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c2585e200cfabb68
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92319843681834595036806620145779151484305262904632466852824719668488735234029675110372001 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP4 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP4 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 4 q11EdgeS002G032082P04AtanP4 q11EdgeS002G032082P04AtanP5 q11EdgeS002G032082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e3fd343eefdfeadc : q11EdgeS002G032082P04AtanP6 = N3.frac (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanP6_exact : (q11EdgeS002G032082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G032082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G032082P04AtanP6 = N3.frac (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3fd343eefdfeadc
  have hBridge2 : q11EdgeS002G032082P04AtanP5 = N3.frac (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f85dc8a5ca62b0f
  have hBridge3 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (132026734749 : Int) * (132026734749 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17431058688482804093001 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G032082P04AtanDown ^ 2) = (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanDown) := pow_two q11EdgeS002G032082P04AtanDown
  have hBridge10 : (q11EdgeS002G032082P04AtanDown ^ 2) = N3.frac (17431058688482804093001) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1609232613329617223990091967944449061460682586228753262125084276038710283865641470797518555704976546510510465001 : Int) * (17431058688482804093001 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G032082P04AtanP5 * (q11EdgeS002G032082P04AtanDown ^ 2)) = N3.frac (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G032082P04AtanP5 * (q11EdgeS002G032082P04AtanDown ^ 2)) = q11EdgeS002G032082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G032082P04AtanDown ^ 2) 5 q11EdgeS002G032082P04AtanP5 q11EdgeS002G032082P04AtanP6 q11EdgeS002G032082P04AtanP5_exact hBridge19
def q11EdgeS002G032082P04AtanSeries : QI := ⟨((22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Rat) / (55 * 2 ^ 520)), ((22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G032082P04AtanShifted : QI := ⟨((22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Rat) / (55 * 2 ^ 520)), ((22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Rat) / (55 * 2 ^ 520))⟩
def q11EdgeS002G032082P04AtanPositive : QI := ⟨((5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Rat) / (1049041748046875 * 2 ^ 520)), ((5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Rat) / (1049041748046875 * 2 ^ 520))⟩
def q11EdgeS002G032082P04AtanValue : QI := ⟨((1595711206127 : Rat) / 1099511627776), ((1595711206129 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_73bcaeca2fe76884 : q11EdgeS002G032082P04AtanSeries.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3c2ea3a4cf6914e : q11EdgeS002G032082P04AtanSeries.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanSeries_exact : atser q11EdgeS002G032082P04AtanRatio = q11EdgeS002G032082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G032082P04AtanRatio q11EdgeS002G032082P04AtanDown q11EdgeS002G032082P04AtanUp q11EdgeS002G032082P04AtanH0 q11EdgeS002G032082P04AtanP6 q11EdgeS002G032082P04AtanSeries
    q11EdgeS002G032082P04AtanDown_exact q11EdgeS002G032082P04AtanUp_exact q11EdgeS002G032082P04AtanH0_exact q11EdgeS002G032082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04AtanDown = N3.frac (132026734749) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G032082P04AtanUp = N3.frac (66013367375) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G032082P04AtanH0 = N3.frac (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_96f0762a9ea5b75f
  have hBridge7 : q11EdgeS002G032082P04AtanP6 = N3.frac (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e3fd343eefdfeadc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (132026734749 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132026734749 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G032082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (132026734749 : Int) * (141346992297080804483317274596448527390312489293997300635533318650120373995063581499062139052463995928334842078695245602931 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (18661581859575633580538459808754905743192448216240483888929566585571137354366936909966620824948218185302880208378700975225579713949319 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) = N3.frac (18661581859575633580538459808754905743192448216240483888929566585571137354366936909966620824948218185302880208378700975225579713949319) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (132026734749 : Int) * (28050628126369113012253169410236150124941672060564189265440319804404072437594692220005746383717890970296878219950585275256326559558001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3703432839182973736135153584559808957996617346236652479436522255505788033733696285300992629058887963581088178528171202023572179662887948707676749 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) = N3.frac (3703432839182973736135153584559808957996617346236652479436522255505788033733696285300992629058887963581088178528171202023572179662887948707676749) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3703432839182973736135153584559808957996617346236652479436522255505788033733696285300992629058887963581088178528171202023572179662887948707676749 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (284879449167921056625781044966139150615124411248973267648963250423522156441053560407768663773760612583160629117551630924890167666375996054436673 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat)) = N3.frac (284879449167921056625781044966139150615124411248973267648963250423522156441053560407768663773760612583160629117551630924890167666375996054436673) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : ((18661581859575633580538459808754905743192448216240483888929566585571137354366936909966620824948218185302880208378700975225579713949319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (284879449167921056625781044966139150615124411248973267648963250423522156441053560407768663773760612583160629117551630924890167666375996054436673 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) - ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat))) = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt37 : ((18661581859575633580538459808754905743192448216240483888929566585571137354366936909966620824948218185302880208378700975225579713949319 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (284879449167921056625781044966139150615124411248973267648963250423522156441053560407768663773760612583160629117551630924890167666375996054436673 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (22560468144908636845563312532812724400187424867010982817289507157062240993079150232494363507525730143307245416348306700753343598764765218925636874693374311159 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) + ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat))) = N3.frac (22560468144908636845563312532812724400187424867010982817289507157062240993079150232494363507525730143307245416348306700753343598764765218925636874693374311159) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((66013367375 : Int) * 1099511627776 - (132026734749 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G032082P04AtanUp - q11EdgeS002G032082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt47 : ((22560468144908636845563312532812724400187424867010982817289507157062240993079150232494363507525730143307245416348306700753343598764765218925636874693374311159 : Int) * 1099511627776 + (1 : Int) * ((55 * 2 ^ 520 : Nat) : Int)) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * ((55 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) + ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P04AtanUp - q11EdgeS002G032082P04AtanDown)) = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G032082P04AtanSeries.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73bcaeca2fe76884
  have hBridge52 : q11EdgeS002G032082P04AtanSeries.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c2ea3a4cf6914e
  have hInt53 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt54 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt55 : (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) - ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat))) = q11EdgeS002G032082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt58 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt59 : (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanH0) + ((q11EdgeS002G032082P04AtanDown * q11EdgeS002G032082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G032082P04AtanUp - q11EdgeS002G032082P04AtanDown)) = q11EdgeS002G032082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6067caf7540929e1 : q11EdgeS002G032082P04AtanShifted.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e63544f79d13b664 : q11EdgeS002G032082P04AtanShifted.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanShifted_exact : atanS q11EdgeS002G032082P04AtanReduced = q11EdgeS002G032082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G032082P04AtanReduced q11EdgeS002G032082P04AtanRatio q11EdgeS002G032082P04AtanIndex q11EdgeS002G032082P04AtanSeries q11EdgeS002G032082P04AtanShifted
    q11EdgeS002G032082P04AtanIndex_exact q11EdgeS002G032082P04AtanRatio_exact q11EdgeS002G032082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04AtanSeries.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_73bcaeca2fe76884
  have hBridge5 : q11EdgeS002G032082P04AtanSeries.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3c2ea3a4cf6914e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt8 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt9 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G032082P04AtanSeries.lo) = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt13 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : ((0 : Int) * ((55 * 2 ^ 520 : Nat) : Int) + (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * 1) * (((55 * 2 ^ 520 : Nat) : Int) : Int) = (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * 1 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G032082P04AtanSeries.hi) = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G032082P04AtanShifted.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6067caf7540929e1
  have hBridge17 : q11EdgeS002G032082P04AtanShifted.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e63544f79d13b664
  have hInt18 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt19 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt20 : (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G032082P04AtanSeries.lo) = q11EdgeS002G032082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt24 : (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * ((55 * 2 ^ 520 : Nat) : Int) = (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G032082P04AtanSeries.hi) = q11EdgeS002G032082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G032082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d15e3db87fd18ef9 : q11EdgeS002G032082P04AtanPositive.lo = N3.frac (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f99b77269d58e0dd : q11EdgeS002G032082P04AtanPositive.hi = N3.frac (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G032082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G032082P04AtanPositive_exact : atanP q11EdgeS002G032082P04AtanMagnitude = q11EdgeS002G032082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G032082P04AtanMagnitude q11EdgeS002G032082P04AtanReduced q11EdgeS002G032082P04AtanShifted q11EdgeS002G032082P04AtanPositive
    q11EdgeS002G032082P04AtanReduced_exact q11EdgeS002G032082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04AtanMagnitude = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (1 : Int) * 990438774350000000000 < (8248321455999867112291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7257882681649867112290 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G032082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G032082P04AtanShifted.lo = N3.frac (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6067caf7540929e1
  have hBridge24 : q11EdgeS002G032082P04AtanShifted.hi = N3.frac (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839) (((55 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e63544f79d13b664
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (22560468145080333015830692105538712247826049013827155715136080570359494625858545678129450616632346978975737474762097181965020963024014857587997730385220270839 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Int) * 100000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P04AtanShifted.hi) = N3.frac (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((55 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt42 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((55 * 2 ^ 520 : Nat) : Int) - (22560468144877300106154841216583888485241149560443319132052120097620855035532562795285847615880875590292131748964159031550412919363027300482335515127386277129 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) = (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Int) * 200000000000000000000 * ((55 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P04AtanShifted.lo) = N3.frac (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G032082P04AtanPositive.lo = N3.frac (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d15e3db87fd18ef9
  have hBridge46 : q11EdgeS002G032082P04AtanPositive.hi = N3.frac (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99b77269d58e0dd
  have hInt47 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G032082P04AtanShifted.hi) = q11EdgeS002G032082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) = (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G032082P04AtanShifted.lo) = q11EdgeS002G032082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G032082P04AtanValue_exact : atanI q11EdgeS002G032082P04AtanArgument = q11EdgeS002G032082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G032082P04AtanArgument q11EdgeS002G032082P04AtanMagnitude q11EdgeS002G032082P04AtanPositive q11EdgeS002G032082P04AtanValue
    q11EdgeS002G032082P04AtanMagnitude_exact q11EdgeS002G032082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04AtanArgument = N3.frac (8248321455999867112291) (990438774350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (990438774350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990438774349999999999 rfl
  have hInt7 : (0 : Int) * 990438774350000000000 ≤ (8248321455999867112291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8248321455999867112291 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G032082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G032082P04AtanPositive.lo = N3.frac (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d15e3db87fd18ef9
  have hBridge10 : q11EdgeS002G032082P04AtanPositive.hi = N3.frac (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971) (((1049041748046875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f99b77269d58e0dd
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1595711206127 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) ≤ (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1365914744624261506191315350269101894286232395319231688940043483403358542956569286500538098383915960672785784384014792870459515177456710459385273084276848449466115689545728 rfl
  have hInt13 : (5225706156631701392532833473962210332494669002041342731632818201612494331333910956993363764629705860360202798695385889167777561695028364402096141840267205497658964348783653 : Int) * 1099511627776 < ((1595711206127 : Int)+1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2234814924061494550823193316241257173152073855328139579491577021502388633088572723871059003174578612193189568156301285239679467023017221899276107264036751550533884310454271 rfl
  have hBridge14 : (rdn q11EdgeS002G032082P04AtanPositive.lo) = N3.frac (1595711206127) 1099511627776 := root129_rdn_cert (1595711206127 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1595711206129 : Int)-1) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) < (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2023093821659026579900736401649582845294442902575466474284691105454092433615789833402984883435211557349906083486311601345086245111636409268869567136739915245272836652138495 rfl
  have hInt17 : (5225706156635573937977698902261595071386173496007588919805320868591489541678563545045762735967379984045094645855513302950354814778778444035537427710014272610280823496618971 : Int) * 1099511627776 ≤ (1595711206129 : Int) * ((1049041748046875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1577635847026729477113772264860776222143863348071904794146929399451654742429352176968612218123283015516069269054004476765052737088837523089791813211573684754727163347861504 rfl
  have hBridge18 : (rup q11EdgeS002G032082P04AtanPositive.hi) = N3.frac (1595711206129) 1099511627776 := root129_rup_cert (1595711206129 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G032082P04AtanValue.lo = N3.frac (1595711206127) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G032082P04AtanValue.hi = N3.frac (1595711206129) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595711206127 : Int) * 1099511627776 = (1595711206127 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G032082P04AtanPositive.lo) = q11EdgeS002G032082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595711206129 : Int) * 1099511627776 = (1595711206129 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G032082P04AtanPositive.hi) = q11EdgeS002G032082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G032082P04 : EV := ⟨⟨((-146484637231 : Rat) / 274877906944), ((-292969273647 : Rat) / 549755813888)⟩, ⟨((550058224041 : Rat) / 1099511627776), ((137514556259 : Rat) / 274877906944)⟩, ⟨((1595711206127 : Rat) / 1099511627776), ((1595711206129 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G032082P04AtU_exact : edge q11EdgeS002G032082P04U q11EdgeS002G032082Y = q11EdgeS002G032082P04 := by
  refine q11Edge082_exact q11EdgeS002G032082P04U q11EdgeS002G032082Y q11EdgeS002G032082P04LogArgument q11EdgeS002G032082P04AtanArgument q11EdgeS002G032082P04LogValue q11EdgeS002G032082P04AtanValue q11EdgeS002G032082P04
    q11EdgeS002G032082P04LogArgument_exact q11EdgeS002G032082P04AtanArgument_exact q11EdgeS002G032082P04LogValue_exact q11EdgeS002G032082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G032082P04U = N3.frac (8248321455999867112291) (5037412290602236045000) := rfl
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
  have hInt18 : (0 : Int) * 5037412290602236045000 ≤ (8248321455999867112291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8248321455999867112291 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G032082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1007482458120447209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1007482458120447208 rfl
  have hInt22 : (0 : Int) * 1007482458120447209 ≤ (198087754870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198087754870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G032082P04LogValue.lo = N3.frac (550058224041) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G032082P04LogValue.hi = N3.frac (137514556259) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (550058224041 : Int) * (1099511627776 : Int) = (550058224041 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) = N3.frac (550058224041) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (137514556259 : Int) * (274877906944 : Int) = (137514556259 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) = N3.frac (137514556259) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G032082P04AtanValue.lo = N3.frac (1595711206127) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G032082P04AtanValue.hi = N3.frac (1595711206129) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((550058224041 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-549453403735 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) - (1 : Rat)) = N3.frac (-549453403735) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1107738677483778660236666077184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8248321455999867112291 : Int) * (-549453403735 : Int) * (1107738677483778660236666077184000 : Int) = (-906413659819911604511195080761377 : Int) * 5037412290602236045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) - (1 : Rat))) = N3.frac (-906413659819911604511195080761377) (1107738677483778660236666077184000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (198087754870000000 : Int) * (1595711206127 : Int) * (8654208417842020783098953728 : Int) = (2469459767520290766316328125 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.lo) = N3.frac (2469459767520290766316328125) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1107738677483778660236666077184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1107738677483778660236666077184000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-906413659819911604511195080761377 : Int) * 8654208417842020783098953728 + (2469459767520290766316328125 : Int) * 1107738677483778660236666077184000) * (1107738677483778660236666077184000 : Int) = (-590322809577314386422705080761377 : Int) * 1107738677483778660236666077184000 * 8654208417842020783098953728 := rfl
  have hBridge57 : ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.lo)) = N3.frac (-590322809577314386422705080761377) (1107738677483778660236666077184000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((137514556259 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-137363350685 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) - (1 : Rat)) = N3.frac (-137363350685) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5037412290602236045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276934669370944665059166519296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8248321455999867112291 : Int) * (-137363350685 : Int) * (276934669370944665059166519296000 : Int) = (-226603414544623908691805381353867 : Int) * 5037412290602236045000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) - (1 : Rat))) = N3.frac (-226603414544623908691805381353867) (276934669370944665059166519296000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1007482458120447209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (198087754870000000 : Int) * (1595711206129 : Int) * (8654208417842020783098953728 : Int) = (2469459767523385887486171875 : Int) * 1007482458120447209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.hi) = N3.frac (2469459767523385887486171875) (8654208417842020783098953728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276934669370944665059166519296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8654208417842020783098953728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276934669370944665059166519296000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-226603414544623908691805381353867 : Int) * 8654208417842020783098953728 + (2469459767523385887486171875 : Int) * 276934669370944665059166519296000) * (276934669370944665059166519296000 : Int) = (-147580701983875560292247881353867 : Int) * 276934669370944665059166519296000 * 8654208417842020783098953728 := rfl
  have hBridge77 : ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.hi)) = N3.frac (-147580701983875560292247881353867) (276934669370944665059166519296000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1107738677483778660236666077184000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-585938548924 : Int) * 1107738677483778660236666077184000 ≤ (-590322809577314386422705080761377 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181476189337802731601177448808448 rfl
  have hInt80 : (-590322809577314386422705080761377 : Int) * 1099511627776 < ((-585938548924 : Int)+1) * 1107738677483778660236666077184000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 926262488145975928635488628375551 rfl
  have hBridge81 : (rdn ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.lo))) = N3.frac (-585938548924) 1099511627776 := root129_rdn_cert (-585938548924 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276934669370944665059166519296000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-585938547294 : Int)-1) * 276934669370944665059166519296000 < (-147580701983875560292247881353867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216678724644877238322202262110207 rfl
  have hInt84 : (-147580701983875560292247881353867 : Int) * 1099511627776 ≤ (-585938547294 : Int) * 276934669370944665059166519296000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60255944726067426736964257185792 rfl
  have hBridge85 : (rup ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.hi))) = N3.frac (-585938547294) 1099511627776 := root129_rup_cert (-585938547294 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G032082P04.g.lo = N3.frac (-146484637231) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-585938548924 : Int) * 274877906944 = (-146484637231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.lo))) = q11EdgeS002G032082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G032082P04.g.hi = N3.frac (-292969273647) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-585938547294 : Int) * 549755813888 = (-292969273647 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G032082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G032082Y * q11EdgeS002G032082P04AtanValue.hi))) = q11EdgeS002G032082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G032082P04.l.lo = N3.frac (550058224041) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (550058224041 : Int) * 1099511627776 = (550058224041 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.lo) = q11EdgeS002G032082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G032082P04.l.hi = N3.frac (137514556259) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (137514556259 : Int) * 274877906944 = (137514556259 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G032082P04LogValue.hi) = q11EdgeS002G032082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G032082P04.a.lo = N3.frac (1595711206127) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1595711206127 : Int) * 1099511627776 = (1595711206127 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G032082P04AtanValue.lo = q11EdgeS002G032082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G032082P04.a.hi = N3.frac (1595711206129) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1595711206129 : Int) * 1099511627776 = (1595711206129 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G032082P04AtanValue.hi = q11EdgeS002G032082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G032082P04_exact : edge (q11EdgeS002G032082X - pinnedEdge 4) q11EdgeS002G032082Y = q11EdgeS002G032082P04 := by
  rw [q11EdgeS002G032082P04U_exact]
  exact q11EdgeS002G032082P04AtU_exact

end Li2Lean.P0.Q11Data
end
