/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G034.Coordinates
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
def q11EdgeS001G034082P07U : Rat := ((31930682598697503163 : Rat) / 25081804737533325625)
def q11EdgeS001G034082P07LogArgument : Rat := ((1030293296821226356573757125610395004569 : Rat) / 629096928891749177544261407472281640625)
def q11EdgeS001G034082P07AtanArgument : Rat := ((31930682598697503163 : Rat) / 3274874898750000000)
theorem q11EdgeS001G034082P07U_exact : q11EdgeS001G034082X - pinnedEdge 7 = q11EdgeS001G034082P07U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (36 : Int) * 200654437900266605000) * (25081804737533325625 : Int) = (31930682598697503163 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 7) = N3.frac (31930682598697503163) (25081804737533325625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P07U = N3.frac (31930682598697503163) (25081804737533325625) := rfl
  have hInt9 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (31930682598697503163 : Int) * 25081804737533325625 = (31930682598697503163 : Int) * 25081804737533325625 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 7) = q11EdgeS001G034082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P07LogArgument_exact : q11EdgeS001G034082P07U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P07LogArgument := by
  have hBridge1 : q11EdgeS001G034082P07U = N3.frac (31930682598697503163) (25081804737533325625) := rfl
  have hInt2 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (31930682598697503163 : Int) * (31930682598697503163 : Int) * (629096928891749177544261407472281640625 : Int) = (1019568491218763533822194625610395004569 : Int) * 25081804737533325625 * 25081804737533325625 := rfl
  have hBridge6 : (q11EdgeS001G034082P07U * q11EdgeS001G034082P07U) = N3.frac (1019568491218763533822194625610395004569) (629096928891749177544261407472281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07U ^ 2) = (q11EdgeS001G034082P07U * q11EdgeS001G034082P07U) := pow_two q11EdgeS001G034082P07U
  have hBridge8 : (q11EdgeS001G034082P07U ^ 2) = N3.frac (1019568491218763533822194625610395004569) (629096928891749177544261407472281640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1019568491218763533822194625610395004569 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 629096928891749177544261407472281640625) * (629096928891749177544261407472281640625 : Int) = (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P07U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P07LogArgument = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := rfl
  have hInt23 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 = (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 := rfl
  have hBridge26 : ((q11EdgeS001G034082P07U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P07AtanArgument_exact : q11EdgeS001G034082P07U / q11EdgeS001G034082Y = q11EdgeS001G034082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P07U = N3.frac (31930682598697503163) (25081804737533325625) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (31930682598697503163 : Int) * 40130887580053321 * (3274874898750000000 : Int) = (31930682598697503163 : Int) * 25081804737533325625 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P07U / q11EdgeS001G034082Y) = N3.frac (31930682598697503163) (3274874898750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P07AtanArgument = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hInt10 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (31930682598697503163 : Int) * 3274874898750000000 = (31930682598697503163 : Int) * 3274874898750000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P07U / q11EdgeS001G034082Y) = q11EdgeS001G034082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P07LogK : Int := 1
def q11EdgeS001G034082P07LogDown : Rat := ((900353671945 : Rat) / 1099511627776)
def q11EdgeS001G034082P07LogUp : Rat := ((450176835973 : Rat) / 549755813888)
def q11EdgeS001G034082P07LogY : Rat := ((-199157955831 : Rat) / 1999865299721)
theorem q11EdgeS001G034082P07LogK_exact : logRed q11EdgeS001G034082P07LogArgument = q11EdgeS001G034082P07LogK := by
  have hBridge1 : q11EdgeS001G034082P07LogArgument = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := rfl
  have hInt2 : (629096928891749177544261407472281640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (301444075992018821172157198941732016904 : Int) * 1030293296821226356573757125610395004569 + (-493685148659320803287087516231154721783 : Int) * 629096928891749177544261407472281640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P07LogArgument.num = (1030293296821226356573757125610395004569 : Int) ∧ q11EdgeS001G034082P07LogArgument.den = (629096928891749177544261407472281640625 : Nat) := N3.canonical hInt2 (301444075992018821172157198941732016904) (-493685148659320803287087516231154721783) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1030293296821226356573757125610395004569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1030293296821226356573757125610395004569 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1030293296821226356573757125610395004569 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 629096928891749177544261407472281640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (629096928891749177544261407472281640625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 629096928891749177544261407472281640625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1258193857783498355088522814944563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1030293296821226356573757125610395004569 : Int) * 1 * (1258193857783498355088522814944563281250 : Int) = (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P07LogArgument / pow2z (1 : Int)) = N3.frac (1030293296821226356573757125610395004569) (1258193857783498355088522814944563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1258193857783498355088522814944563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258193857783498355088522814944563281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1030293296821226356573757125610395004569 : Int) * 3 ≤ (4 : Int) * 1258193857783498355088522814944563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1941895540670314350632819882947068111293 rfl
  have hBridge42 : (q11EdgeS001G034082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1258193857783498355088522814944563281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1258193857783498355088522814944563281249 rfl
  have hInt45 : (2 : Int) * 1258193857783498355088522814944563281250 ≤ (1030293296821226356573757125610395004569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 574492174896682359544225746942058451207 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1030293296821226356573757125610395004569 : Int) - (Nat.log2 629096928891749177544261407472281640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G034082P07LogDown_exact : rdn (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK) = q11EdgeS001G034082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogArgument = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := rfl
  have hInt10 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258193857783498355088522814944563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1030293296821226356573757125610395004569 : Int) * 1 * (1258193857783498355088522814944563281250 : Int) = (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK) = N3.frac (1030293296821226356573757125610395004569) (1258193857783498355088522814944563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1258193857783498355088522814944563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900353671945 : Int) * 1258193857783498355088522814944563281250 ≤ (1030293296821226356573757125610395004569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 590254953146503422719037172144877777294 rfl
  have hInt18 : (1030293296821226356573757125610395004569 : Int) * 1099511627776 < ((900353671945 : Int)+1) * 1258193857783498355088522814944563281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 667938904636994932369485642799685503955 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK)) = N3.frac (900353671945) 1099511627776 := root129_rdn_cert (900353671945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P07LogDown = N3.frac (900353671945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900353671945 : Int) * 1099511627776 = (900353671945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK)) = q11EdgeS001G034082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P07LogUp_exact : rup (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK) = q11EdgeS001G034082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogArgument = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := rfl
  have hInt10 : (629096928891749177544261407472281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1258193857783498355088522814944563281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1030293296821226356573757125610395004569 : Int) * 1 * (1258193857783498355088522814944563281250 : Int) = (1030293296821226356573757125610395004569 : Int) * 629096928891749177544261407472281640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK) = N3.frac (1030293296821226356573757125610395004569) (1258193857783498355088522814944563281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1258193857783498355088522814944563281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900353671946 : Int)-1) * 1258193857783498355088522814944563281250 < (1030293296821226356573757125610395004569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590254953146503422719037172144877777293 rfl
  have hInt18 : (1030293296821226356573757125610395004569 : Int) * 1099511627776 ≤ (900353671946 : Int) * 1258193857783498355088522814944563281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 667938904636994932369485642799685503956 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK)) = N3.frac (900353671946) 1099511627776 := root129_rup_cert (900353671946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P07LogUp = N3.frac (450176835973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900353671946 : Int) * 549755813888 = (450176835973 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P07LogArgument / pow2z q11EdgeS001G034082P07LogK)) = q11EdgeS001G034082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P07LogY_exact : logCoordinate q11EdgeS001G034082P07LogDown = q11EdgeS001G034082P07LogY := by
  have hBridge1 : q11EdgeS001G034082P07LogDown = N3.frac (900353671945) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900353671945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199157955831 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P07LogDown - (1 : Rat)) = N3.frac (-199157955831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900353671945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999865299721 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P07LogDown + (1 : Rat)) = N3.frac (1999865299721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199157955831 : Int) * 1099511627776 * (1999865299721 : Int) = (-199157955831 : Int) * 1099511627776 * (1999865299721 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P07LogDown - (1 : Rat)) / (q11EdgeS001G034082P07LogDown + (1 : Rat))) = N3.frac (-199157955831) (1999865299721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P07LogDown = ((q11EdgeS001G034082P07LogDown - (1 : Rat)) / (q11EdgeS001G034082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P07LogDown = N3.frac (-199157955831) (1999865299721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt23 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199157955831 : Int) * 1999865299721 = (-199157955831 : Int) * 1999865299721 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P07LogDown = q11EdgeS001G034082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P07LogH0 : Rat := ((395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892 : Rat) / 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385)
def q11EdgeS001G034082P07LogH1 : Rat := ((99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361 : Rat) / 295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955)
def q11EdgeS001G034082P07LogH2 : Rat := ((4961175092389669679396065073645522088856807340355391829068154316430542757472 : Rat) / 24630044631746636750841985345662561262520000431648349611695772008110480713585)
def q11EdgeS001G034082P07LogH3 : Rat := ((177320806532092516619277317790411481339755264547991 : Rat) / 1231668132041455727126341307779972070065966336438637)
def q11EdgeS001G034082P07LogH4 : Rat := ((44351048409646859711561300 : Rat) / 395946660485788351105106259)
def q11EdgeS001G034082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P07LogP1 : Rat := ((39663891370782546900561 : Rat) / 3999461217028165162677841)
def q11EdgeS001G034082P07LogP2 : Rat := ((1573224278673238187412175771768717627622114721 : Rat) / 15995690026512412040601835165973663247609952421281)
def q11EdgeS001G034082P07LogP3 : Rat := ((62400196891173048974815298703637032541798617807855148605458921258481 : Rat) / 63974141900640614937251909988733925357194806315969739251157849371715534321)
def q11EdgeS001G034082P07LogP4 : Rat := ((2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841 : Rat) / 255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961)
def q11EdgeS001G034082P07LogP5 : Rat := ((98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801 : Rat) / 1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201)
def q11EdgeS001G034082P07LogP6 : Rat := ((3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361 : Rat) / 4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041)
theorem q11EdgeS001G034082P07LogH6_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 6 0 = q11EdgeS001G034082P07LogH6 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P07LogH5_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 5 1 = q11EdgeS001G034082P07LogH5 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3999461217028165162677841 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH6)) = q11EdgeS001G034082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 5 0 q11EdgeS001G034082P07LogH6 q11EdgeS001G034082P07LogH5 q11EdgeS001G034082P07LogH6_exact hBridge32
theorem q11EdgeS001G034082P07LogH4_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 4 2 = q11EdgeS001G034082P07LogH4 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH4 = N3.frac (44351048409646859711561300) (395946660485788351105106259) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43994073387309816789456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (1 : Int) * (43994073387309816789456251 : Int) = (39663891370782546900561 : Int) * 3999461217028165162677841 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH5) = N3.frac (39663891370782546900561) (43994073387309816789456251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43994073387309816789456251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395946660485788351105106259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43994073387309816789456251 + (39663891370782546900561 : Int) * 9) * (395946660485788351105106259 : Int) = (44351048409646859711561300 : Int) * 9 * 43994073387309816789456251 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH5)) = N3.frac (44351048409646859711561300) (395946660485788351105106259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395946660485788351105106259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395946660485788351105106259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44351048409646859711561300 : Int) * 395946660485788351105106259 = (44351048409646859711561300 : Int) * 395946660485788351105106259 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH5)) = q11EdgeS001G034082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 4 1 q11EdgeS001G034082P07LogH5 q11EdgeS001G034082P07LogH4 q11EdgeS001G034082P07LogH5_exact hBridge32
theorem q11EdgeS001G034082P07LogH3_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 3 3 = q11EdgeS001G034082P07LogH3 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH3 = N3.frac (177320806532092516619277317790411481339755264547991) (1231668132041455727126341307779972070065966336438637) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH4 = N3.frac (44351048409646859711561300) (395946660485788351105106259) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395946660485788351105106259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175952590291636532446620186825710295723709476634091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (44351048409646859711561300 : Int) * (175952590291636532446620186825710295723709476634091 : Int) = (195459462922283453236732994957312230863683987700 : Int) * 3999461217028165162677841 * 395946660485788351105106259 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH4) = N3.frac (195459462922283453236732994957312230863683987700) (175952590291636532446620186825710295723709476634091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175952590291636532446620186825710295723709476634091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1231668132041455727126341307779972070065966336438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175952590291636532446620186825710295723709476634091 + (195459462922283453236732994957312230863683987700 : Int) * 7) * (1231668132041455727126341307779972070065966336438637 : Int) = (177320806532092516619277317790411481339755264547991 : Int) * 7 * 175952590291636532446620186825710295723709476634091 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH4)) = N3.frac (177320806532092516619277317790411481339755264547991) (1231668132041455727126341307779972070065966336438637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1231668132041455727126341307779972070065966336438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1231668132041455727126341307779972070065966336438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177320806532092516619277317790411481339755264547991 : Int) * 1231668132041455727126341307779972070065966336438637 = (177320806532092516619277317790411481339755264547991 : Int) * 1231668132041455727126341307779972070065966336438637 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH4)) = q11EdgeS001G034082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 3 2 q11EdgeS001G034082P07LogH4 q11EdgeS001G034082P07LogH3 q11EdgeS001G034082P07LogH4_exact hBridge32
theorem q11EdgeS001G034082P07LogH2_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 2 4 = q11EdgeS001G034082P07LogH2 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH2 = N3.frac (4961175092389669679396065073645522088856807340355391829068154316430542757472) (24630044631746636750841985345662561262520000431648349611695772008110480713585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH3 = N3.frac (177320806532092516619277317790411481339755264547991) (1231668132041455727126341307779972070065966336438637) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1231668132041455727126341307779972070065966336438637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4926008926349327350168397069132512252504000086329669922339154401622096142717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (177320806532092516619277317790411481339755264547991 : Int) * (4926008926349327350168397069132512252504000086329669922339154401622096142717 : Int) = (7033233208068465845533600902601967270561450805144381345799982961689322951 : Int) * 3999461217028165162677841 * 1231668132041455727126341307779972070065966336438637 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH3) = N3.frac (7033233208068465845533600902601967270561450805144381345799982961689322951) (4926008926349327350168397069132512252504000086329669922339154401622096142717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4926008926349327350168397069132512252504000086329669922339154401622096142717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24630044631746636750841985345662561262520000431648349611695772008110480713585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4926008926349327350168397069132512252504000086329669922339154401622096142717 + (7033233208068465845533600902601967270561450805144381345799982961689322951 : Int) * 5) * (24630044631746636750841985345662561262520000431648349611695772008110480713585 : Int) = (4961175092389669679396065073645522088856807340355391829068154316430542757472 : Int) * 5 * 4926008926349327350168397069132512252504000086329669922339154401622096142717 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH3)) = N3.frac (4961175092389669679396065073645522088856807340355391829068154316430542757472) (24630044631746636750841985345662561262520000431648349611695772008110480713585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24630044631746636750841985345662561262520000431648349611695772008110480713585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24630044631746636750841985345662561262520000431648349611695772008110480713585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4961175092389669679396065073645522088856807340355391829068154316430542757472 : Int) * 24630044631746636750841985345662561262520000431648349611695772008110480713585 = (4961175092389669679396065073645522088856807340355391829068154316430542757472 : Int) * 24630044631746636750841985345662561262520000431648349611695772008110480713585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH3)) = q11EdgeS001G034082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 2 3 q11EdgeS001G034082P07LogH3 q11EdgeS001G034082P07LogH2 q11EdgeS001G034082P07LogH3_exact hBridge32
theorem q11EdgeS001G034082P07LogH1_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 1 5 = q11EdgeS001G034082P07LogH1 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH1 = N3.frac (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361) (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH2 = N3.frac (4961175092389669679396065073645522088856807340355391829068154316430542757472) (24630044631746636750841985345662561262520000431648349611695772008110480713585) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24630044631746636750841985345662561262520000431648349611695772008110480713585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (4961175092389669679396065073645522088856807340355391829068154316430542757472 : Int) * (98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985 : Int) = (196779509935975924065438221112993027305072661348706435721885906825359642947661238688334699923741792 : Int) * 3999461217028165162677841 * 24630044631746636750841985345662561262520000431648349611695772008110480713585 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH2) = N3.frac (196779509935975924065438221112993027305072661348706435721885906825359642947661238688334699923741792) (98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985 + (196779509935975924065438221112993027305072661348706435721885906825359642947661238688334699923741792 : Int) * 3) * (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 : Int) = (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361 : Int) * 3 * 98506908278343429868995040935530143093824991637183890183179515055747074527674663329890613483147169985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH2)) = N3.frac (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361) (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361 : Int) * 295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 = (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361 : Int) * 295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH2)) = q11EdgeS001G034082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 1 4 q11EdgeS001G034082P07LogH2 q11EdgeS001G034082P07LogH1 q11EdgeS001G034082P07LogH2_exact hBridge32
theorem q11EdgeS001G034082P07LogH0_exact : hsum (q11EdgeS001G034082P07LogY ^ 2) 0 6 = q11EdgeS001G034082P07LogH0 := by
  have hBridge1 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt2 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge6 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge8 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P07LogH0 = N3.frac (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892) (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P07LogH1 = N3.frac (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361) (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955) := rfl
  have hInt19 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39663891370782546900561 : Int) * (99097246808151357641191355598869122175740209621230009490345172776223153456517647045955617582918395361 : Int) * (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) = (1310194144180714307780693553656288225364406249770936091998051324170382235929412478430622790743450109081098439758914050232507 : Int) * 3999461217028165162677841 * 295520724835030289606985122806590429281474974911551670549538545167241223583023989989671840449441509955 := rfl
  have hBridge23 : ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH1) = N3.frac (1310194144180714307780693553656288225364406249770936091998051324170382235929412478430622790743450109081098439758914050232507) (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 + (1310194144180714307780693553656288225364406249770936091998051324170382235929412478430622790743450109081098439758914050232507 : Int) * 1) * (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) = (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892 : Int) * 1 * 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH1)) = N3.frac (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892) (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892 : Int) * 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 = (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892 : Int) * 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P07LogY ^ 2) * q11EdgeS001G034082P07LogH1)) = q11EdgeS001G034082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 0 5 q11EdgeS001G034082P07LogH1 q11EdgeS001G034082P07LogH0 q11EdgeS001G034082P07LogH1_exact hBridge32
theorem q11EdgeS001G034082P07LogP0_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P07LogP0 := by
  have hBridge1 : q11EdgeS001G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P07LogP1_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P07LogP1 := by
  have hBridge1 : q11EdgeS001G034082P07LogP1 = N3.frac (39663891370782546900561) (3999461217028165162677841) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39663891370782546900561 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP0 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39663891370782546900561 : Int) * 3999461217028165162677841 = (39663891370782546900561 : Int) * 3999461217028165162677841 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP0 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 0 q11EdgeS001G034082P07LogP0 q11EdgeS001G034082P07LogP1 q11EdgeS001G034082P07LogP0_exact hBridge19
theorem q11EdgeS001G034082P07LogP2_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P07LogP2 := by
  have hBridge1 : q11EdgeS001G034082P07LogP2 = N3.frac (1573224278673238187412175771768717627622114721) (15995690026512412040601835165973663247609952421281) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP1 = N3.frac (39663891370782546900561) (3999461217028165162677841) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15995690026512412040601835165973663247609952421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39663891370782546900561 : Int) * (39663891370782546900561 : Int) * (15995690026512412040601835165973663247609952421281 : Int) = (1573224278673238187412175771768717627622114721 : Int) * 3999461217028165162677841 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP1 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (1573224278673238187412175771768717627622114721) (15995690026512412040601835165973663247609952421281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15995690026512412040601835165973663247609952421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15995690026512412040601835165973663247609952421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1573224278673238187412175771768717627622114721 : Int) * 15995690026512412040601835165973663247609952421281 = (1573224278673238187412175771768717627622114721 : Int) * 15995690026512412040601835165973663247609952421281 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP1 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 1 q11EdgeS001G034082P07LogP1 q11EdgeS001G034082P07LogP2 q11EdgeS001G034082P07LogP1_exact hBridge19
theorem q11EdgeS001G034082P07LogP3_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P07LogP3 := by
  have hBridge1 : q11EdgeS001G034082P07LogP3 = N3.frac (62400196891173048974815298703637032541798617807855148605458921258481) (63974141900640614937251909988733925357194806315969739251157849371715534321) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP2 = N3.frac (1573224278673238187412175771768717627622114721) (15995690026512412040601835165973663247609952421281) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (15995690026512412040601835165973663247609952421281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63974141900640614937251909988733925357194806315969739251157849371715534321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1573224278673238187412175771768717627622114721 : Int) * (39663891370782546900561 : Int) * (63974141900640614937251909988733925357194806315969739251157849371715534321 : Int) = (62400196891173048974815298703637032541798617807855148605458921258481 : Int) * 15995690026512412040601835165973663247609952421281 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP2 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (62400196891173048974815298703637032541798617807855148605458921258481) (63974141900640614937251909988733925357194806315969739251157849371715534321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63974141900640614937251909988733925357194806315969739251157849371715534321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63974141900640614937251909988733925357194806315969739251157849371715534321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62400196891173048974815298703637032541798617807855148605458921258481 : Int) * 63974141900640614937251909988733925357194806315969739251157849371715534321 = (62400196891173048974815298703637032541798617807855148605458921258481 : Int) * 63974141900640614937251909988733925357194806315969739251157849371715534321 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP2 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 2 q11EdgeS001G034082P07LogP2 q11EdgeS001G034082P07LogP3 q11EdgeS001G034082P07LogP2_exact hBridge19
theorem q11EdgeS001G034082P07LogP4_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P07LogP4 := by
  have hBridge1 : q11EdgeS001G034082P07LogP4 = N3.frac (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841) (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP3 = N3.frac (62400196891173048974815298703637032541798617807855148605458921258481) (63974141900640614937251909988733925357194806315969739251157849371715534321) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (63974141900640614937251909988733925357194806315969739251157849371715534321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62400196891173048974815298703637032541798617807855148605458921258481 : Int) * (39663891370782546900561 : Int) * (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 : Int) = (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841 : Int) * 63974141900640614937251909988733925357194806315969739251157849371715534321 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP3 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841) (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841 : Int) * 255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 = (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841 : Int) * 255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP3 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 3 q11EdgeS001G034082P07LogP3 q11EdgeS001G034082P07LogP4 q11EdgeS001G034082P07LogP3_exact hBridge19
theorem q11EdgeS001G034082P07LogP5_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P07LogP5 := by
  have hBridge1 : q11EdgeS001G034082P07LogP5 = N3.frac (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801) (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP4 = N3.frac (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841) (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2475034631006930607080347490889899053195031922260438151027900508574222015484800860084907841 : Int) * (39663891370782546900561 : Int) * (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 : Int) = (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801 : Int) * 255862099424268649010376729702675696347597380875802312164102636508433959812141982675040554501680961 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP4 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801) (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801 : Int) * 1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 = (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801 : Int) * 1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP4 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 4 q11EdgeS001G034082P07LogP4 q11EdgeS001G034082P07LogP5 q11EdgeS001G034082P07LogP4_exact hBridge19
theorem q11EdgeS001G034082P07LogP6_exact : (q11EdgeS001G034082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P07LogP6 := by
  have hBridge1 : q11EdgeS001G034082P07LogP6 = N3.frac (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361) (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041) := rfl
  have hBridge2 : q11EdgeS001G034082P07LogP5 = N3.frac (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801) (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201) := rfl
  have hBridge3 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hInt4 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge8 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge10 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge9.trans hBridge8
  have hInt11 : (1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98169504743183759995638667593589752726684341276000244365982659387372416763671432243929875042748983820267876198801 : Int) * (39663891370782546900561 : Int) * (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 : Int) = (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361 : Int) * 1023310543554766887959365615571887474257633121603033126490350264575241152095913117484234463893713609079331375042854606285201 * 3999461217028165162677841 := rfl
  have hBridge15 : (q11EdgeS001G034082P07LogP5 * (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361) (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361 : Int) * 4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 = (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361 : Int) * 4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 := rfl
  have hBridge19 : (q11EdgeS001G034082P07LogP5 * (q11EdgeS001G034082P07LogY ^ 2)) = q11EdgeS001G034082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07LogY ^ 2) 5 q11EdgeS001G034082P07LogP5 q11EdgeS001G034082P07LogP6 q11EdgeS001G034082P07LogP5_exact hBridge19
def q11EdgeS001G034082P07LogPositive : QI := ⟨((67800484311 : Rat) / 137438953472), ((542403874491 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P07LogPositive_exact : logPos q11EdgeS001G034082P07LogArgument q11EdgeS001G034082P07LogK = q11EdgeS001G034082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P07LogArgument q11EdgeS001G034082P07LogK q11EdgeS001G034082P07LogDown q11EdgeS001G034082P07LogUp q11EdgeS001G034082P07LogY q11EdgeS001G034082P07LogH0 q11EdgeS001G034082P07LogP6 q11EdgeS001G034082P07LogPositive
    q11EdgeS001G034082P07LogDown_exact q11EdgeS001G034082P07LogUp_exact q11EdgeS001G034082P07LogY_exact q11EdgeS001G034082P07LogH0_exact q11EdgeS001G034082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07LogDown = N3.frac (900353671945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P07LogUp = N3.frac (450176835973) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P07LogY = N3.frac (-199157955831) (1999865299721) := rfl
  have hBridge7 : q11EdgeS001G034082P07LogH0 = N3.frac (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892) (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385) := rfl
  have hBridge8 : q11EdgeS001G034082P07LogP6 = N3.frac (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361) (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900353671945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900353671944 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999865299721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999865299720 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199157955831 : Int) * 1 < (0 : Int) * 1999865299721 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199157955830 rfl
  have hBridge16 : q11EdgeS001G034082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P07LogY) = N3.frac (199157955831) (1999865299721) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199157955831) (1999865299721))
  have hInt18 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199157955831 : Int) * (395284753412765966172136455548832965814553158066938689790782903185638225792855962709860891389823189604623677831257937470034892 : Int) * (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) = (-78724103460847370802450392357099370669291510791296936922737752063555286965998812776715458475568694998177180782894442181825368906964855252 : Int) * 1999865299721 * 393974559268585251864355761995176677589188751817167753698784851861467843556926550231430268599079739495542579391499023419802385 := rfl
  have hBridge22 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0) = N3.frac (-78724103460847370802450392357099370669291510791296936922737752063555286965998812776715458475568694998177180782894442181825368906964855252) (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78724103460847370802450392357099370669291510791296936922737752063555286965998812776715458475568694998177180782894442181825368906964855252 : Int) * (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) = (-157448206921694741604900784714198741338583021582593873845475504127110573931997625553430916951137389996354361565788884363650737813929710504 : Int) * 1 * 787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) = N3.frac (-157448206921694741604900784714198741338583021582593873845475504127110573931997625553430916951137389996354361565788884363650737813929710504) (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8184830377249681572819737635686708606933373722233860212262401518131699547166946422089364230872166139964579595324345711135011640549707148818468990355507205539561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199157955831 : Int) * (3893784572057162646081550624879540402699416426039318110449536676328128620895291106695784943318736841445927890515534351859495784814427361 : Int) * (8184830377249681572819737635686708606933373722233860212262401518131699547166946422089364230872166139964579595324345711135011640549707148818468990355507205539561 : Int) = (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 1999865299721 * 4092690831923301191798436958828413352862565817649076703009194628393854750361852819507554417547408729208065478596681476329173656068509513546528931041 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) = N3.frac (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991) (8184830377249681572819737635686708606933373722233860212262401518131699547166946422089364230872166139964579595324345711135011640549707148818468990355507205539561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999865299721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199157955831 : Int) * (-199157955831 : Int) * (3999461217028165162677841 : Int) = (39663891370782546900561 : Int) * 1999865299721 * 1999865299721 := rfl
  have hBridge37 : (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) = N3.frac (39663891370782546900561) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P07LogY ^ 2) = (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogY) := pow_two q11EdgeS001G034082P07LogY
  have hBridge39 : (q11EdgeS001G034082P07LogY ^ 2) = N3.frac (39663891370782546900561) (3999461217028165162677841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3999461217028165162677841 - (39663891370782546900561 : Int) * 1) * (3999461217028165162677841 : Int) = (3959797325657382615777280 : Int) * 1 * 3999461217028165162677841 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2)) = N3.frac (3959797325657382615777280) (3999461217028165162677841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8184830377249681572819737635686708606933373722233860212262401518131699547166946422089364230872166139964579595324345711135011640549707148818468990355507205539561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3999461217028165162677841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8103658888052759002757292862301069791305357653188595695052074203667577442999362992001294536066395780241409662846398795073556234522913885573721890570757870714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3959797325657382615777280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 3999461217028165162677841 * (8103658888052759002757292862301069791305357653188595695052074203667577442999362992001294536066395780241409662846398795073556234522913885573721890570757870714880 : Int) = (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 8184830377249681572819737635686708606933373722233860212262401518131699547166946422089364230872166139964579595324345711135011640549707148818468990355507205539561 * (3959797325657382615777280 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))) = N3.frac (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991) (8103658888052759002757292862301069791305357653188595695052074203667577442999362992001294536066395780241409662846398795073556234522913885573721890570757870714880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8103658888052759002757292862301069791305357653188595695052074203667577442999362992001294536066395780241409662846398795073556234522913885573721890570757870714880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * (4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 : Int) = (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 1 * 8103658888052759002757292862301069791305357653188595695052074203667577442999362992001294536066395780241409662846398795073556234522913885573721890570757870714880 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2)))) = N3.frac (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991) (4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G034082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G034082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G034082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450176835973 : Int) * 1099511627776 - (900353671945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900353671945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900353671945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900353671945 : Int) = (1 : Int) * 1099511627776 * (900353671945 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) / q11EdgeS001G034082P07LogDown) = N3.frac (1) (900353671945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157448206921694741604900784714198741338583021582593873845475504127110573931997625553430916951137389996354361565788884363650737813929710504 : Int) * 4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 - (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585) * (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) = (-8906614124266773636923681456639529402226271911053540193697529542379559649529658161904793631505783060312806947108257077370629832146093140569994937958454888248317 : Int) * 787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 * 4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) = N3.frac (-8906614124266773636923681456639529402226271911053540193697529542379559649529658161904793631505783060312806947108257077370629832146093140569994937958454888248317) (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8906614124266773636923681456639529402226271911053540193697529542379559649529658161904793631505783060312806947108257077370629832146093140569994937958454888248317 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840) * (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Int) = (2096847685178417104636551472027507600208185396385738136793860774098930540483314307964088399087966494621262129141492408639540307155445900290978670289260459896081340483109818003 : Int) * 44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogK : Rat) * L2.lo)) = N3.frac (2096847685178417104636551472027507600208185396385738136793860774098930540483314307964088399087966494621262129141492408639540307155445900290978670289260459896081340483109818003) (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157448206921694741604900784714198741338583021582593873845475504127110573931997625553430916951137389996354361565788884363650737813929710504 : Int) * 4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 + (775478175817189635075492544573749957216390329746614394510267204938571983143151329903206246095347830423400556994103794266996674230002404893595891991 : Int) * 787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585) * (1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624 : Int) = (-254474689264277517630162950990510530464161411771279417326945829305723822029171702236446980064226072082820265566826921860478844247777691821055282430022736532129 : Int) * 787896050054118123259350109999057347283251946862082073144156674121428973725976454104161856026410138011031861878297632270921895084615634585 * 4051829444026379501378646431150534895652678826594297847526037101833788721499681496000647268033197890120704831423199397536778117261456942786860945285378935357440 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) = N3.frac (-254474689264277517630162950990510530464161411771279417326945829305723822029171702236446980064226072082820265566826921860478844247777691821055282430022736532129) (1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900353671945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-254474689264277517630162950990510530464161411771279417326945829305723822029171702236446980064226072082820265566826921860478844247777691821055282430022736532129 : Int) * 900353671945 + (1 : Int) * 1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624) * (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) = (-8906614124200210210283515616633750266470966657838380699046701230522320033931522335670809016143505919574379719633782353488233432645590185148555203357204204211203 : Int) * 1273432110979719271861860306933025252919413345501065037793897374862047883899899898743060569953290765466507232733005524940130265425029324875870582803976236826624 * 900353671945 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) / q11EdgeS001G034082P07LogDown)) = N3.frac (-8906614124200210210283515616633750266470966657838380699046701230522320033931522335670809016143505919574379719633782353488233432645590185148555203357204204211203) (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8906614124200210210283515616633750266470966657838380699046701230522320033931522335670809016143505919574379719633782353488233432645590185148555203357204204211203 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840) * (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Int) = (2096847685184765087680673783036921253607697722050050058724460728603875999078678137992065035144749563964298241681054624508845360165066390250156096998543021237154326170188214637 : Int) * 44570123884290174515165110742655883852179467092537276322786408120171675936496496456007119948365176791327753145655193372904559289876026370655470398139168288931840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) / q11EdgeS001G034082P07LogDown)) + ((q11EdgeS001G034082P07LogK : Rat) * L2.hi)) = N3.frac (2096847685184765087680673783036921253607697722050050058724460728603875999078678137992065035144749563964298241681054624508845360165066390250156096998543021237154326170188214637) (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542403874488 : Int) * 4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 ≤ (2096847685178417104636551472027507600208185396385738136793860774098930540483314307964088399087966494621262129141492408639540307155445900290978670289260459896081340483109818003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2261112432954253132935125730960497764686722051602278745057884297661962462843485927817994644394065045913864202392724416020295065482978337006118852625839086284162227045639651328 rfl
  have hInt115 : (2096847685178417104636551472027507600208185396385738136793860774098930540483314307964088399087966494621262129141492408639540307155445900290978670289260459896081340483109818003 : Int) * 1099511627776 < ((542403874488 : Int)+1) * 4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989425809794977682491234470174745064843943068764511675740074850761392252169683976510076944919935731457328076054922046697196016696665901528376539042401297715837772954360348671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogK : Rat) * L2.lo))) = N3.frac (542403874488) 1099511627776 := root129_rdn_cert (542403874488 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542403874491 : Int)-1) * 4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 < (2096847685184765087680673783036921253607697722050050058724460728603875999078678137992065035144749563964298241681054624508845360165066390250156096998543021237154326170188214637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739717117393161309281737037306885341368413643785686385466091423102548313831524849652138005245182519496656814382529199095105604141526091055336218543086337504079879819138957311 rfl
  have hInt119 : (2096847685184765087680673783036921253607697722050050058724460728603875999078678137992065035144749563964298241681054624508845360165066390250156096998543021237154326170188214637 : Int) * 1099511627776 ≤ (542403874491 : Int) * 4250538242749230815426360201135242829530665120366790420797959148423354715013169904328071589314000777371192278447646462717491082179644238534495391668240384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3510821125356069506144623163828357488162251476581104035331867725320806401181645054675933584068818257874535464065117263622385478038118147479159173125154046495920120180861042688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) / q11EdgeS001G034082P07LogDown)) + ((q11EdgeS001G034082P07LogK : Rat) * L2.hi))) = N3.frac (542403874491) 1099511627776 := root129_rup_cert (542403874491 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P07LogPositive.lo = N3.frac (67800484311) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G034082P07LogPositive.hi = N3.frac (542403874491) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542403874488 : Int) * 137438953472 = (67800484311 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogK : Rat) * L2.lo))) = q11EdgeS001G034082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542403874491 : Int) * 1099511627776 = (542403874491 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P07LogY * q11EdgeS001G034082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P07LogY) * q11EdgeS001G034082P07LogP6) / ((1 : Rat) - (q11EdgeS001G034082P07LogY ^ 2))))) + ((q11EdgeS001G034082P07LogUp - q11EdgeS001G034082P07LogDown) / q11EdgeS001G034082P07LogDown)) + ((q11EdgeS001G034082P07LogK : Rat) * L2.hi))) = q11EdgeS001G034082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P07LogValue : QI := ⟨((67800484311 : Rat) / 137438953472), ((542403874491 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P07LogValue_exact : logI q11EdgeS001G034082P07LogArgument = q11EdgeS001G034082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P07LogArgument q11EdgeS001G034082P07LogK q11EdgeS001G034082P07LogPositive q11EdgeS001G034082P07LogValue q11EdgeS001G034082P07LogK_exact q11EdgeS001G034082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07LogArgument = N3.frac (1030293296821226356573757125610395004569) (629096928891749177544261407472281640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (629096928891749177544261407472281640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 629096928891749177544261407472281640624 rfl
  have hInt7 : (0 : Int) * 629096928891749177544261407472281640625 < (1030293296821226356573757125610395004569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030293296821226356573757125610395004568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P07LogPositive.lo = N3.frac (67800484311) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G034082P07LogPositive.hi = N3.frac (542403874491) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082P07LogValue.lo = N3.frac (67800484311) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G034082P07LogValue.hi = N3.frac (542403874491) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (67800484311 : Int) * 137438953472 = (67800484311 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G034082P07LogPositive.lo = q11EdgeS001G034082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542403874491 : Int) * 1099511627776 = (542403874491 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082P07LogPositive.hi = q11EdgeS001G034082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P07AtanMagnitude : Rat := ((31930682598697503163 : Rat) / 3274874898750000000)
def q11EdgeS001G034082P07AtanReduced : Rat := ((3274874898750000000 : Rat) / 31930682598697503163)
def q11EdgeS001G034082P07AtanRatio : Rat := ((3274874898750000000 : Rat) / 31930682598697503163)
def q11EdgeS001G034082P07AtanDown : Rat := ((56384059745 : Rat) / 549755813888)
def q11EdgeS001G034082P07AtanUp : Rat := ((112768119491 : Rat) / 1099511627776)
def q11EdgeS001G034082P07AtanIndex : Nat := 0
theorem q11EdgeS001G034082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P07AtanArgument = q11EdgeS001G034082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P07AtanArgument = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3274874898750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274874898749999999 rfl
  have hInt5 : (0 : Int) * 3274874898750000000 ≤ (31930682598697503163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31930682598697503163 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P07AtanMagnitude = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hInt8 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31930682598697503163 : Int) * 3274874898750000000 = (31930682598697503163 : Int) * 3274874898750000000 := rfl
  have hBridge11 : q11EdgeS001G034082P07AtanArgument = q11EdgeS001G034082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P07AtanMagnitude = q11EdgeS001G034082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P07AtanMagnitude = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3274874898750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274874898749999999 rfl
  have hInt5 : (1 : Int) * 3274874898750000000 < (31930682598697503163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28655807699947503162 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3274874898750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3274874898750000000 * (31930682598697503163 : Int) = (3274874898750000000 : Int) * 1 * (31930682598697503163 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P07AtanMagnitude) = N3.frac (3274874898750000000) (31930682598697503163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P07AtanReduced = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hInt14 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3274874898750000000 : Int) * 31930682598697503163 = (3274874898750000000 : Int) * 31930682598697503163 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P07AtanMagnitude) = q11EdgeS001G034082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P07AtanIndex_exact : atIdx q11EdgeS001G034082P07AtanReduced = q11EdgeS001G034082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P07AtanReduced = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (31930682598697503163 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31930682598697503162 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3274874898750000000 : Int) * 8 < (1 : Int) * 31930682598697503163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5731683408697503162 rfl
  have hBridge13 : q11EdgeS001G034082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P07AtanIndex]
theorem q11EdgeS001G034082P07AtanRatio_exact : (q11EdgeS001G034082P07AtanReduced - (q11EdgeS001G034082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P07AtanReduced * ((q11EdgeS001G034082P07AtanIndex : Rat) / 4)) = q11EdgeS001G034082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P07AtanReduced = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3274874898750000000 : Int) * 1 - (0 : Int) * 31930682598697503163) * (31930682598697503163 : Int) = (3274874898750000000 : Int) * 31930682598697503163 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P07AtanReduced - ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (3274874898750000000) (31930682598697503163) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3274874898750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 31930682598697503163 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P07AtanReduced * ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P07AtanReduced * ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3274874898750000000 : Int) * 1 * (31930682598697503163 : Int) = (3274874898750000000 : Int) * 31930682598697503163 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P07AtanReduced - ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P07AtanReduced * ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3274874898750000000) (31930682598697503163) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P07AtanRatio = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hInt35 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (31930682598697503163 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3274874898750000000 : Int) * 31930682598697503163 = (3274874898750000000 : Int) * 31930682598697503163 := rfl
  have hBridge38 : ((q11EdgeS001G034082P07AtanReduced - ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P07AtanReduced * ((q11EdgeS001G034082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P07AtanDown_exact : rdn q11EdgeS001G034082P07AtanRatio = q11EdgeS001G034082P07AtanDown := by
  have hBridge1 : q11EdgeS001G034082P07AtanRatio = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hInt2 : 0 < (31930682598697503163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112768119490 : Int) * 31930682598697503163 ≤ (3274874898750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191932630163053130 rfl
  have hInt4 : (3274874898750000000 : Int) * 1099511627776 < ((112768119490 : Int)+1) * 31930682598697503163 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31738749968534450032 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P07AtanRatio) = N3.frac (112768119490) 1099511627776 := root129_rdn_cert (112768119490 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112768119490 : Int) * 549755813888 = (56384059745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P07AtanRatio) = q11EdgeS001G034082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P07AtanUp_exact : rup q11EdgeS001G034082P07AtanRatio = q11EdgeS001G034082P07AtanUp := by
  have hBridge1 : q11EdgeS001G034082P07AtanRatio = N3.frac (3274874898750000000) (31930682598697503163) := rfl
  have hInt2 : 0 < (31930682598697503163 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112768119491 : Int)-1) * 31930682598697503163 < (3274874898750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 191932630163053129 rfl
  have hInt4 : (3274874898750000000 : Int) * 1099511627776 ≤ (112768119491 : Int) * 31930682598697503163 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31738749968534450033 rfl
  have hBridge5 : (rup q11EdgeS001G034082P07AtanRatio) = N3.frac (112768119491) 1099511627776 := root129_rup_cert (112768119491 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P07AtanUp = N3.frac (112768119491) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112768119491 : Int) * 1099511627776 = (112768119491 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P07AtanRatio) = q11EdgeS001G034082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P07AtanH0 : Rat := ((1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G034082P07AtanH1 : Rat := ((1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G034082P07AtanH2 : Rat := ((18989060325294171277563902900480681465248759415283849004572485431799493637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G034082P07AtanH3 : Rat := ((8969693229776866397648096693261257634001735131839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G034082P07AtanH4 : Rat := ((3295933544200280665256759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G034082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P07AtanP1 : Rat := ((3179162193327729465025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G034082P07AtanP2 : Rat := ((10107072251484379498586598201895572698250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G034082P07AtanP3 : Rat := ((32132021987150912813918807895164049228703247219934298084621890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G034082P07AtanP4 : Rat := ((102152909496725524179470424312381481125952034116283155500491615402103155018935312890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G034082P07AtanP5 : Rat := ((324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G034082P07AtanP6 : Rat := ((1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G034082P07AtanH6_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 6 0 = q11EdgeS001G034082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P07AtanH5_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 5 1 = q11EdgeS001G034082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3179162193327729465025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH6)) = q11EdgeS001G034082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 5 0 q11EdgeS001G034082P07AtanH6 q11EdgeS001G034082P07AtanH5 q11EdgeS001G034082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_02fb079b8a9b450f : q11EdgeS001G034082P07AtanH4 = N3.frac (3295933544200280665256759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanH4_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 4 2 = q11EdgeS001G034082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH4 = N3.frac (3295933544200280665256759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02fb079b8a9b450f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3179162193327729465025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3179162193327729465025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH5) = N3.frac (-3179162193327729465025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3179162193327729465025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295933544200280665256759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH5)) = N3.frac (3295933544200280665256759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295933544200280665256759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295933544200280665256759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH5)) = q11EdgeS001G034082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 4 1 q11EdgeS001G034082P07AtanH5 q11EdgeS001G034082P07AtanH4 q11EdgeS001G034082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ba1b1db64bd803d2 : q11EdgeS001G034082P07AtanH3 = N3.frac (8969693229776866397648096693261257634001735131839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanH3_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 3 3 = q11EdgeS001G034082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH3 = N3.frac (8969693229776866397648096693261257634001735131839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba1b1db64bd803d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH4 = N3.frac (3295933544200280665256759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_02fb079b8a9b450f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3179162193327729465025 : Int) * (3295933544200280665256759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10478307315442201248171887024391935731335353975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH4) = N3.frac (-10478307315442201248171887024391935731335353975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10478307315442201248171887024391935731335353975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8969693229776866397648096693261257634001735131839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH4)) = N3.frac (8969693229776866397648096693261257634001735131839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8969693229776866397648096693261257634001735131839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8969693229776866397648096693261257634001735131839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH4)) = q11EdgeS001G034082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 3 2 q11EdgeS001G034082P07AtanH4 q11EdgeS001G034082P07AtanH3 q11EdgeS001G034082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_291b1288c2dbd29a : q11EdgeS001G034082P07AtanH2 = N3.frac (18989060325294171277563902900480681465248759415283849004572485431799493637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanH2_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 2 4 = q11EdgeS001G034082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH2 = N3.frac (18989060325294171277563902900480681465248759415283849004572485431799493637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_291b1288c2dbd29a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH3 = N3.frac (8969693229776866397648096693261257634001735131839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba1b1db64bd803d2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3179162193327729465025 : Int) * (8969693229776866397648096693261257634001735131839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-28516109601854308241048069950246617789142931114492505267606343314430975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH3) = N3.frac (-28516109601854308241048069950246617789142931114492505267606343314430975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-28516109601854308241048069950246617789142931114492505267606343314430975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18989060325294171277563902900480681465248759415283849004572485431799493637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH3)) = N3.frac (18989060325294171277563902900480681465248759415283849004572485431799493637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18989060325294171277563902900480681465248759415283849004572485431799493637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18989060325294171277563902900480681465248759415283849004572485431799493637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH3)) = q11EdgeS001G034082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 2 3 q11EdgeS001G034082P07AtanH3 q11EdgeS001G034082P07AtanH2 q11EdgeS001G034082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9b72c2e94949bfe1 : q11EdgeS001G034082P07AtanH1 = N3.frac (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanH1_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 1 5 = q11EdgeS001G034082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH1 = N3.frac (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b72c2e94949bfe1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH2 = N3.frac (18989060325294171277563902900480681465248759415283849004572485431799493637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_291b1288c2dbd29a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3179162193327729465025 : Int) * (18989060325294171277563902900480681465248759415283849004572485431799493637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-12073860534598957102126756094255592544804055765035321634114687491122329911338544022743980309185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH2) = N3.frac (-12073860534598957102126756094255592544804055765035321634114687491122329911338544022743980309185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-12073860534598957102126756094255592544804055765035321634114687491122329911338544022743980309185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH2)) = N3.frac (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH2)) = q11EdgeS001G034082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 1 4 q11EdgeS001G034082P07AtanH2 q11EdgeS001G034082P07AtanH1 q11EdgeS001G034082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8e0b5c1b6e2d453e : q11EdgeS001G034082P07AtanH0 = N3.frac (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanH0_exact : hsum (-q11EdgeS001G034082P07AtanDown ^ 2) 0 6 = q11EdgeS001G034082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge8 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (-3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P07AtanH0 = N3.frac (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e0b5c1b6e2d453e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P07AtanH1 = N3.frac (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9b72c2e94949bfe1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3179162193327729465025 : Int) * (1915320691409659750059006111582176198366230103080225576247786138317208750773536327287038215324991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-6089115130227917177928422652102107267642419173466998868627133423647547999699295674265285768576588939190453056942939775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH1) = N3.frac (-6089115130227917177928422652102107267642419173466998868627133423647547999699295674265285768576588939190453056942939775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-6089115130227917177928422652102107267642419173466998868627133423647547999699295674265285768576588939190453056942939775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH1)) = N3.frac (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P07AtanDown ^ 2)) * q11EdgeS001G034082P07AtanH1)) = q11EdgeS001G034082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P07AtanDown ^ 2) 0 5 q11EdgeS001G034082P07AtanH1 q11EdgeS001G034082P07AtanH0 q11EdgeS001G034082P07AtanH1_exact hBridge33
theorem q11EdgeS001G034082P07AtanP0_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bc1844564a03c60d : q11EdgeS001G034082P07AtanP1 = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP1_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP1 = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc1844564a03c60d
  have hBridge2 : q11EdgeS001G034082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP0 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3179162193327729465025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3179162193327729465025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP0 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 0 q11EdgeS001G034082P07AtanP0 q11EdgeS001G034082P07AtanP1 q11EdgeS001G034082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_69a6d2b962bfaec1 : q11EdgeS001G034082P07AtanP2 = N3.frac (10107072251484379498586598201895572698250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP2_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP2 = N3.frac (10107072251484379498586598201895572698250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69a6d2b962bfaec1
  have hBridge2 : q11EdgeS001G034082P07AtanP1 = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_bc1844564a03c60d
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3179162193327729465025 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10107072251484379498586598201895572698250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP1 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (10107072251484379498586598201895572698250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10107072251484379498586598201895572698250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10107072251484379498586598201895572698250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP1 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 1 q11EdgeS001G034082P07AtanP1 q11EdgeS001G034082P07AtanP2 q11EdgeS001G034082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f3d161a60839a960 : q11EdgeS001G034082P07AtanP3 = N3.frac (32132021987150912813918807895164049228703247219934298084621890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP3_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP3 = N3.frac (32132021987150912813918807895164049228703247219934298084621890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3d161a60839a960
  have hBridge2 : q11EdgeS001G034082P07AtanP2 = N3.frac (10107072251484379498586598201895572698250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_69a6d2b962bfaec1
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10107072251484379498586598201895572698250625 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32132021987150912813918807895164049228703247219934298084621890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP2 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (32132021987150912813918807895164049228703247219934298084621890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32132021987150912813918807895164049228703247219934298084621890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32132021987150912813918807895164049228703247219934298084621890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP2 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 2 q11EdgeS001G034082P07AtanP2 q11EdgeS001G034082P07AtanP3 q11EdgeS001G034082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0300c6000e439dc1 : q11EdgeS001G034082P07AtanP4 = N3.frac (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP4_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP4 = N3.frac (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0300c6000e439dc1
  have hBridge2 : q11EdgeS001G034082P07AtanP3 = N3.frac (32132021987150912813918807895164049228703247219934298084621890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f3d161a60839a960
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32132021987150912813918807895164049228703247219934298084621890625 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP3 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP3 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 3 q11EdgeS001G034082P07AtanP3 q11EdgeS001G034082P07AtanP4 q11EdgeS001G034082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d52c16bc477a6ccd : q11EdgeS001G034082P07AtanP5 = N3.frac (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP5_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP5 = N3.frac (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d52c16bc477a6ccd
  have hBridge2 : q11EdgeS001G034082P07AtanP4 = N3.frac (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0300c6000e439dc1
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102152909496725524179470424312381481125952034116283155500491615402103155018935312890625 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP4 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP4 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 4 q11EdgeS001G034082P07AtanP4 q11EdgeS001G034082P07AtanP5 q11EdgeS001G034082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6b705f89a4412522 : q11EdgeS001G034082P07AtanP6 = N3.frac (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanP6_exact : (q11EdgeS001G034082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P07AtanP6 = N3.frac (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b705f89a4412522
  have hBridge2 : q11EdgeS001G034082P07AtanP5 = N3.frac (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d52c16bc477a6ccd
  have hBridge3 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56384059745 : Int) * (56384059745 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3179162193327729465025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P07AtanDown ^ 2) = (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanDown) := pow_two q11EdgeS001G034082P07AtanDown
  have hBridge10 : (q11EdgeS001G034082P07AtanDown ^ 2) = N3.frac (3179162193327729465025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324760667810418962149588817764191770836676314287058968434642963793457846362446663108720857979350517587890625 : Int) * (3179162193327729465025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P07AtanP5 * (q11EdgeS001G034082P07AtanDown ^ 2)) = N3.frac (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P07AtanP5 * (q11EdgeS001G034082P07AtanDown ^ 2)) = q11EdgeS001G034082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P07AtanDown ^ 2) 5 q11EdgeS001G034082P07AtanP5 q11EdgeS001G034082P07AtanP6 q11EdgeS001G034082P07AtanP5_exact hBridge19
def q11EdgeS001G034082P07AtanSeries : QI := ⟨((29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Rat) / (693 * 2 ^ 507)), ((29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS001G034082P07AtanShifted : QI := ⟨((29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Rat) / (693 * 2 ^ 507)), ((29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Rat) / (693 * 2 ^ 507))⟩
def q11EdgeS001G034082P07AtanPositive : QI := ⟨((40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Rat) / (66089630126953125 * 2 ^ 507)), ((40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS001G034082P07AtanValue : QI := ⟨((1614733631071 : Rat) / 1099511627776), ((1614733631073 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9bfb9e4beecb285e : q11EdgeS001G034082P07AtanSeries.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fae25b46d17c99be : q11EdgeS001G034082P07AtanSeries.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanSeries_exact : atser q11EdgeS001G034082P07AtanRatio = q11EdgeS001G034082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P07AtanRatio q11EdgeS001G034082P07AtanDown q11EdgeS001G034082P07AtanUp q11EdgeS001G034082P07AtanH0 q11EdgeS001G034082P07AtanP6 q11EdgeS001G034082P07AtanSeries
    q11EdgeS001G034082P07AtanDown_exact q11EdgeS001G034082P07AtanUp_exact q11EdgeS001G034082P07AtanH0_exact q11EdgeS001G034082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07AtanDown = N3.frac (56384059745) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G034082P07AtanUp = N3.frac (112768119491) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G034082P07AtanH0 = N3.frac (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8e0b5c1b6e2d453e
  have hBridge7 : q11EdgeS001G034082P07AtanP6 = N3.frac (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_6b705f89a4412522
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56384059745 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56384059745 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (56384059745 : Int) * (1741468663692260024845071563869467452215254176950216491748215575641458704009744989363180251168079189561865111569144963457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (98191073177669701534939699426016636207037824113521808561415686514107574265835732542467944785065083061147382824345760318125329738465 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) = N3.frac (98191073177669701534939699426016636207037824113521808561415686514107574265835732542467944785065083061147382824345760318125329738465) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56384059745 : Int) * (1032466836982749695878941124517885734315262101817814946739383901951342946095603390917506487429191030408034977245176872949462890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (58214671821166534386818796652153953564714935014229951062307414872115742755638816075317276153632598515544755885041768317474789990660400390625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) = N3.frac (58214671821166534386818796652153953564714935014229951062307414872115742755638816075317276153632598515544755885041768317474789990660400390625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58214671821166534386818796652153953564714935014229951062307414872115742755638816075317276153632598515544755885041768317474789990660400390625 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4478051678551271875909138204011842581901148847248457774023647297855057135049139698101328934894815270426519683464751409036522306973876953125 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat)) = N3.frac (4478051678551271875909138204011842581901148847248457774023647297855057135049139698101328934894815270426519683464751409036522306973876953125) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((98191073177669701534939699426016636207037824113521808561415686514107574265835732542467944785065083061147382824345760318125329738465 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (4478051678551271875909138204011842581901148847248457774023647297855057135049139698101328934894815270426519683464751409036522306973876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) - ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat))) = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((98191073177669701534939699426016636207037824113521808561415686514107574265835732542467944785065083061147382824345760318125329738465 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (4478051678551271875909138204011842581901148847248457774023647297855057135049139698101328934894815270426519683464751409036522306973876953125 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (29676430905041696967392585140352902678619558078027801571466894312935944044803400614921767930696882120110039550802720309427041264430311362928195854553580585 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) + ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat))) = N3.frac (29676430905041696967392585140352902678619558078027801571466894312935944044803400614921767930696882120110039550802720309427041264430311362928195854553580585) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112768119491 : Int) * 549755813888 - (56384059745 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G034082P07AtanUp - q11EdgeS001G034082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((29676430905041696967392585140352902678619558078027801571466894312935944044803400614921767930696882120110039550802720309427041264430311362928195854553580585 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 507 : Nat) : Int)) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * ((693 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) + ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P07AtanUp - q11EdgeS001G034082P07AtanDown)) = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P07AtanSeries.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bfb9e4beecb285e
  have hBridge52 : q11EdgeS001G034082P07AtanSeries.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae25b46d17c99be
  have hInt53 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) - ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat))) = q11EdgeS001G034082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanH0) + ((q11EdgeS001G034082P07AtanDown * q11EdgeS001G034082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P07AtanUp - q11EdgeS001G034082P07AtanDown)) = q11EdgeS001G034082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e7b75f476803906d : q11EdgeS001G034082P07AtanShifted.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18eef2bd46b2d052 : q11EdgeS001G034082P07AtanShifted.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanShifted_exact : atanS q11EdgeS001G034082P07AtanReduced = q11EdgeS001G034082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P07AtanReduced q11EdgeS001G034082P07AtanRatio q11EdgeS001G034082P07AtanIndex q11EdgeS001G034082P07AtanSeries q11EdgeS001G034082P07AtanShifted
    q11EdgeS001G034082P07AtanIndex_exact q11EdgeS001G034082P07AtanRatio_exact q11EdgeS001G034082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07AtanSeries.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9bfb9e4beecb285e
  have hBridge5 : q11EdgeS001G034082P07AtanSeries.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fae25b46d17c99be
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P07AtanSeries.lo) = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 507 : Nat) : Int) + (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * 1) * (((693 * 2 ^ 507 : Nat) : Int) : Int) = (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * 1 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P07AtanSeries.hi) = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P07AtanShifted.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7b75f476803906d
  have hBridge17 : q11EdgeS001G034082P07AtanShifted.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18eef2bd46b2d052
  have hInt18 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P07AtanSeries.lo) = q11EdgeS001G034082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * ((693 * 2 ^ 507 : Nat) : Int) = (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P07AtanSeries.hi) = q11EdgeS001G034082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1a3e00486bb991ff : q11EdgeS001G034082P07AtanPositive.lo = N3.frac (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2152be778e8f35f : q11EdgeS001G034082P07AtanPositive.hi = N3.frac (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G034082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P07AtanPositive_exact : atanP q11EdgeS001G034082P07AtanMagnitude = q11EdgeS001G034082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P07AtanMagnitude q11EdgeS001G034082P07AtanReduced q11EdgeS001G034082P07AtanShifted q11EdgeS001G034082P07AtanPositive
    q11EdgeS001G034082P07AtanReduced_exact q11EdgeS001G034082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07AtanMagnitude = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3274874898750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274874898749999999 rfl
  have hInt7 : (1 : Int) * 3274874898750000000 < (31930682598697503163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28655807699947503162 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P07AtanShifted.lo = N3.frac (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7b75f476803906d
  have hBridge24 : q11EdgeS001G034082P07AtanShifted.hi = N3.frac (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689) (((693 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_18eef2bd46b2d052
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (29676430905305780432403447276137503127868418460093692503213332912489825364752177789604641169801297663252495597679400004650080179184528336456729397243675689 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Int) * 100000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P07AtanShifted.hi) = N3.frac (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 507 : Nat) : Int) - (29676430905035490387766113077532892613068797664209286579164607950461147269648573505732589823075313678206275336837909153145759118977386743010730061096549335 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Int) * 200000000000000000000 * ((693 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P07AtanShifted.lo) = N3.frac (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P07AtanPositive.lo = N3.frac (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a3e00486bb991ff
  have hBridge46 : q11EdgeS001G034082P07AtanPositive.hi = N3.frac (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2152be778e8f35f
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P07AtanShifted.hi) = q11EdgeS001G034082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P07AtanShifted.lo) = q11EdgeS001G034082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P07AtanValue_exact : atanI q11EdgeS001G034082P07AtanArgument = q11EdgeS001G034082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P07AtanArgument q11EdgeS001G034082P07AtanMagnitude q11EdgeS001G034082P07AtanPositive q11EdgeS001G034082P07AtanValue
    q11EdgeS001G034082P07AtanMagnitude_exact q11EdgeS001G034082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07AtanArgument = N3.frac (31930682598697503163) (3274874898750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3274874898750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274874898749999999 rfl
  have hInt7 : (0 : Int) * 3274874898750000000 ≤ (31930682598697503163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31930682598697503163 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P07AtanPositive.lo = N3.frac (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1a3e00486bb991ff
  have hBridge10 : q11EdgeS001G034082P07AtanPositive.hi = N3.frac (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d2152be778e8f35f
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1614733631071 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4046759841629998368299995655781031953851933685426035610496324410424317421491220152308782121705037682402487982229614065169106980444455347528048023817537364784712559624192 rfl
  have hInt13 : (40667004810604037273493804595241212583040423469436023391411846951454032470479417300612690172956571522920365147851930707114055610277414674394175334800996353030073748745767 : Int) * 1099511627776 < ((1614733631071 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23644398499092979120947324411376270444660431279269324486084741484236580050535628804406381134909361498573640827589711242562674743021103458452868353372862635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P07AtanPositive.lo) = N3.frac (1614733631071) 1099511627776 := root129_rdn_cert (1614733631071 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1614733631073 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4697567037704508253711884144715079242297227328429255308311515499630738176904988125074577787343066715947486494286307761631175113733333737409764317005179016168480067026943 rfl
  have hInt17 : (40667004810629814140987352835999985181019765995892988141705564339825471278017948954155213424309586015301274897091840438338485915982618401748225720635724350192607725162969 : Int) * 1099511627776 ≤ (1614733631073 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 22993591303018469235535435922442223156215137636266104788269550395030159295121860831640585469271332465028642315533017546100606609732225068571152060185220983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS001G034082P07AtanPositive.hi) = N3.frac (1614733631073) 1099511627776 := root129_rup_cert (1614733631073 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P07AtanValue.lo = N3.frac (1614733631071) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082P07AtanValue.hi = N3.frac (1614733631073) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614733631071 : Int) * 1099511627776 = (1614733631071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P07AtanPositive.lo) = q11EdgeS001G034082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614733631073 : Int) * 1099511627776 = (1614733631073 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P07AtanPositive.hi) = q11EdgeS001G034082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P07 : EV := ⟨⟨((-843657121435 : Rat) / 1099511627776), ((-843657121431 : Rat) / 1099511627776)⟩, ⟨((67800484311 : Rat) / 274877906944), ((542403874491 : Rat) / 2199023255552)⟩, ⟨((1614733631071 : Rat) / 1099511627776), ((1614733631073 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082P07AtU_exact : edge q11EdgeS001G034082P07U q11EdgeS001G034082Y = q11EdgeS001G034082P07 := by
  refine q11Edge082_exact q11EdgeS001G034082P07U q11EdgeS001G034082Y q11EdgeS001G034082P07LogArgument q11EdgeS001G034082P07AtanArgument q11EdgeS001G034082P07LogValue q11EdgeS001G034082P07AtanValue q11EdgeS001G034082P07
    q11EdgeS001G034082P07LogArgument_exact q11EdgeS001G034082P07AtanArgument_exact q11EdgeS001G034082P07LogValue_exact q11EdgeS001G034082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P07U = N3.frac (31930682598697503163) (25081804737533325625) := rfl
  have hBridge5 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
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
  have hInt17 : 0 < (25081804737533325625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25081804737533325624 rfl
  have hInt18 : (0 : Int) * 25081804737533325625 ≤ (31930682598697503163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31930682598697503163 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P07LogValue.lo = N3.frac (67800484311) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G034082P07LogValue.hi = N3.frac (542403874491) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (67800484311 : Int) * (274877906944 : Int) = (67800484311 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) = N3.frac (67800484311) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542403874491 : Int) * (2199023255552 : Int) = (542403874491 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) = N3.frac (542403874491) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P07AtanValue.lo = N3.frac (1614733631071) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082P07AtanValue.hi = N3.frac (1614733631073) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((67800484311 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-207077422633 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) - (1 : Rat)) = N3.frac (-207077422633) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6894433988631263825247600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (31930682598697503163 : Int) * (-207077422633 : Int) * (6894433988631263825247600640000 : Int) = (-6612123455450661597806405288179 : Int) * 25081804737533325625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) - (1 : Rat))) = N3.frac (-6612123455450661597806405288179) (6894433988631263825247600640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1614733631071 : Int) * (344721699431563191262380032 : Int) = (66100632957023262238265625 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.lo) = N3.frac (66100632957023262238265625) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6894433988631263825247600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6894433988631263825247600640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6612123455450661597806405288179 : Int) * 344721699431563191262380032 + (66100632957023262238265625 : Int) * 6894433988631263825247600640000) * (6894433988631263825247600640000 : Int) = (-5290110796310196353041092788179 : Int) * 6894433988631263825247600640000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.lo)) = N3.frac (-5290110796310196353041092788179) (6894433988631263825247600640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542403874491 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656619381061 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656619381061) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25081804737533325625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (31930682598697503163 : Int) * (-1656619381061 : Int) * (55155471909050110601980805120000 : Int) = (-52896987643509500734655149795943 : Int) * 25081804737533325625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) - (1 : Rat))) = N3.frac (-52896987643509500734655149795943) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1614733631073 : Int) * (344721699431563191262380032 : Int) = (66100632957105134110734375 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.hi) = N3.frac (66100632957105134110734375) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55155471909050110601980805120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-52896987643509500734655149795943 : Int) * 344721699431563191262380032 + (66100632957105134110734375 : Int) * 55155471909050110601980805120000) * (55155471909050110601980805120000 : Int) = (-42320886370372679276937649795943 : Int) * 55155471909050110601980805120000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.hi)) = N3.frac (-42320886370372679276937649795943) (55155471909050110601980805120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6894433988631263825247600640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-843657121435 : Int) * 6894433988631263825247600640000 ≤ (-5290110796310196353041092788179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5861987696046932734317057540096 rfl
  have hInt80 : (-5290110796310196353041092788179 : Int) * 1099511627776 < ((-843657121435 : Int)+1) * 6894433988631263825247600640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032446292584331090930543099903 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.lo))) = N3.frac (-843657121435) 1099511627776 := root129_rdn_cert (-843657121435 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55155471909050110601980805120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-843657121431 : Int)-1) * 55155471909050110601980805120000 < (-42320886370372679276937649795943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157008364252701259845160927231 rfl
  have hInt84 : (-42320886370372679276937649795943 : Int) * 1099511627776 ≤ (-843657121431 : Int) * 55155471909050110601980805120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53998463544797409342135644192768 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.hi))) = N3.frac (-843657121431) 1099511627776 := root129_rup_cert (-843657121431 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P07.g.lo = N3.frac (-843657121435) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-843657121435 : Int) * 1099511627776 = (-843657121435 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.lo))) = q11EdgeS001G034082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P07.g.hi = N3.frac (-843657121431) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-843657121431 : Int) * 1099511627776 = (-843657121431 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P07AtanValue.hi))) = q11EdgeS001G034082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P07.l.lo = N3.frac (67800484311) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (67800484311 : Int) * 274877906944 = (67800484311 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.lo) = q11EdgeS001G034082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P07.l.hi = N3.frac (542403874491) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542403874491 : Int) * 2199023255552 = (542403874491 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P07LogValue.hi) = q11EdgeS001G034082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P07.a.lo = N3.frac (1614733631071) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1614733631071 : Int) * 1099511627776 = (1614733631071 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082P07AtanValue.lo = q11EdgeS001G034082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P07.a.hi = N3.frac (1614733631073) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1614733631073 : Int) * 1099511627776 = (1614733631073 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082P07AtanValue.hi = q11EdgeS001G034082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P07_exact : edge (q11EdgeS001G034082X - pinnedEdge 7) q11EdgeS001G034082Y = q11EdgeS001G034082P07 := by
  rw [q11EdgeS001G034082P07U_exact]
  exact q11EdgeS001G034082P07AtU_exact

end Li2Lean.P0.Q11Data
end
