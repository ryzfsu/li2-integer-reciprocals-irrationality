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
def q11EdgeS001G034082P08U : Rat := ((230363656052046699679 : Rat) / 200654437900266605000)
def q11EdgeS001G034082P08LogArgument : Rat := ((53753801588223292700385791795476018703041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082P08AtanArgument : Rat := ((32909093721720957097 : Rat) / 3742714170000000000)
theorem q11EdgeS001G034082P08U_exact : q11EdgeS001G034082X - pinnedEdge 8 = q11EdgeS001G034082P08U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (40 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (230363656052046699679 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 8) = N3.frac (230363656052046699679) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P08U = N3.frac (230363656052046699679) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230363656052046699679 : Int) * 200654437900266605000 = (230363656052046699679 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 8) = q11EdgeS001G034082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P08LogArgument_exact : q11EdgeS001G034082P08U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P08LogArgument := by
  have hBridge1 : q11EdgeS001G034082P08U = N3.frac (230363656052046699679) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230363656052046699679 : Int) * (230363656052046699679 : Int) * (40262203449071947362832730078226025000000 : Int) = (53067414029665672044285791795476018703041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082P08U * q11EdgeS001G034082P08U) = N3.frac (53067414029665672044285791795476018703041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08U ^ 2) = (q11EdgeS001G034082P08U * q11EdgeS001G034082P08U) := pow_two q11EdgeS001G034082P08U
  have hBridge8 : (q11EdgeS001G034082P08U ^ 2) = N3.frac (53067414029665672044285791795476018703041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt10 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5239799838000000 : Int) * (5239799838000000 : Int) * (1610488137962877894513309203129041 : Int) = (27455502342304826244000000000000 : Int) * 40130887580053321 * 40130887580053321 := rfl
  have hBridge14 : (q11EdgeS001G034082Y * q11EdgeS001G034082Y) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G034082Y ^ 2) = (q11EdgeS001G034082Y * q11EdgeS001G034082Y) := pow_two q11EdgeS001G034082Y
  have hBridge16 : (q11EdgeS001G034082Y ^ 2) = N3.frac (27455502342304826244000000000000) (1610488137962877894513309203129041) := hBridge15.trans hBridge14
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1610488137962877894513309203129041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((53067414029665672044285791795476018703041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P08U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P08LogArgument = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 = (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P08U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P08AtanArgument_exact : q11EdgeS001G034082P08U / q11EdgeS001G034082Y = q11EdgeS001G034082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P08U = N3.frac (230363656052046699679) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230363656052046699679 : Int) * 40130887580053321 * (3742714170000000000 : Int) = (32909093721720957097 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P08U / q11EdgeS001G034082Y) = N3.frac (32909093721720957097) (3742714170000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P08AtanArgument = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hInt10 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32909093721720957097 : Int) * 3742714170000000000 = (32909093721720957097 : Int) * 3742714170000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P08U / q11EdgeS001G034082Y) = q11EdgeS001G034082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P08LogK : Int := 1
def q11EdgeS001G034082P08LogDown : Rat := ((733975351823 : Rat) / 1099511627776)
def q11EdgeS001G034082P08LogUp : Rat := ((45873459489 : Rat) / 68719476736)
def q11EdgeS001G034082P08LogY : Rat := ((-365536275953 : Rat) / 1833486979599)
theorem q11EdgeS001G034082P08LogK_exact : logRed q11EdgeS001G034082P08LogArgument = q11EdgeS001G034082P08LogK := by
  have hBridge1 : q11EdgeS001G034082P08LogArgument = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8717675027007195282140043773381318765439 : Int) * 53753801588223292700385791795476018703041 + (11638910282322251571247629512088420607603 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P08LogArgument.num = (53753801588223292700385791795476018703041 : Int) ∧ q11EdgeS001G034082P08LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-8717675027007195282140043773381318765439) (11638910282322251571247629512088420607603) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53753801588223292700385791795476018703041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53753801588223292700385791795476018703041 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53753801588223292700385791795476018703041 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40262203449071947362832730078226025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40262203449071947362832730078226025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40262203449071947362832730078226025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80524406898143894725665460156452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53753801588223292700385791795476018703041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P08LogArgument / pow2z (1 : Int)) = N3.frac (53753801588223292700385791795476018703041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80524406898143894725665460156452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80524406898143894725665460156452049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53753801588223292700385791795476018703041 : Int) * 3 ≤ (4 : Int) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160836222827905700801504465239380143890877 rfl
  have hBridge42 : (q11EdgeS001G034082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80524406898143894725665460156452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80524406898143894725665460156452049999999 rfl
  have hInt45 : (2 : Int) * 80524406898143894725665460156452050000000 ≤ (53753801588223292700385791795476018703041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212590968382088649826455073523956109123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53753801588223292700385791795476018703041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G034082P08LogDown_exact : rdn (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK) = q11EdgeS001G034082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogArgument = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80524406898143894725665460156452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53753801588223292700385791795476018703041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK) = N3.frac (53753801588223292700385791795476018703041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80524406898143894725665460156452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733975351823 : Int) * 80524406898143894725665460156452050000000 ≤ (53753801588223292700385791795476018703041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11953371809900414095380974772843121266816 rfl
  have hInt18 : (53753801588223292700385791795476018703041 : Int) * 1099511627776 < ((733975351823 : Int)+1) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68571035088243480630284485383608928733183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK)) = N3.frac (733975351823) 1099511627776 := root129_rdn_cert (733975351823 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P08LogDown = N3.frac (733975351823) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733975351823 : Int) * 1099511627776 = (733975351823 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK)) = q11EdgeS001G034082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P08LogUp_exact : rup (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK) = q11EdgeS001G034082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogArgument = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80524406898143894725665460156452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53753801588223292700385791795476018703041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (53753801588223292700385791795476018703041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK) = N3.frac (53753801588223292700385791795476018703041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80524406898143894725665460156452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733975351824 : Int)-1) * 80524406898143894725665460156452050000000 < (53753801588223292700385791795476018703041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11953371809900414095380974772843121266815 rfl
  have hInt18 : (53753801588223292700385791795476018703041 : Int) * 1099511627776 ≤ (733975351824 : Int) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 68571035088243480630284485383608928733184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK)) = N3.frac (733975351824) 1099511627776 := root129_rup_cert (733975351824 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P08LogUp = N3.frac (45873459489) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733975351824 : Int) * 68719476736 = (45873459489 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P08LogArgument / pow2z q11EdgeS001G034082P08LogK)) = q11EdgeS001G034082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P08LogY_exact : logCoordinate q11EdgeS001G034082P08LogDown = q11EdgeS001G034082P08LogY := by
  have hBridge1 : q11EdgeS001G034082P08LogDown = N3.frac (733975351823) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733975351823 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365536275953 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P08LogDown - (1 : Rat)) = N3.frac (-365536275953) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733975351823 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833486979599 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P08LogDown + (1 : Rat)) = N3.frac (1833486979599) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365536275953 : Int) * 1099511627776 * (1833486979599 : Int) = (-365536275953 : Int) * 1099511627776 * (1833486979599 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P08LogDown - (1 : Rat)) / (q11EdgeS001G034082P08LogDown + (1 : Rat))) = N3.frac (-365536275953) (1833486979599) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P08LogDown = ((q11EdgeS001G034082P08LogDown - (1 : Rat)) / (q11EdgeS001G034082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P08LogDown = N3.frac (-365536275953) (1833486979599) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt23 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365536275953 : Int) * 1833486979599 = (-365536275953 : Int) * 1833486979599 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P08LogDown = q11EdgeS001G034082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P08LogH0 : Rat := ((167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252 : Rat) / 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385)
def q11EdgeS001G034082P08LogH1 : Rat := ((16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363 : Rat) / 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385)
def q11EdgeS001G034082P08LogH2 : Rat := ((3010914439969793965543008927225501106793202988973307275568946350334697824352 : Rat) / 14626072122930416586992319574405397947802705075020427160099941483761201124385)
def q11EdgeS001G034082P08LogH3 : Rat := ((128277335249144298355199110334403116280389055777655 : Rat) / 870165871440847330841673010285718548525870788203277)
def q11EdgeS001G034082P08LogH4 : Rat := ((4242330052143110239859188 : Rat) / 36978419547949702264208811)
def q11EdgeS001G034082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P08LogP1 : Rat := ((133616769037587766058209 : Rat) / 3361674504359063842200801)
def q11EdgeS001G034082P08LogP2 : Rat := ((17853440968044072710664345170688648545576287681 : Rat) / 11300855473257757543398350782931409721115205041601)
def q11EdgeS001G034082P08LogP3 : Rat := ((2385519098353352207640926673252485262870588651377700068691560775623329 : Rat) / 37989797721897185940239791102351682981305727467585525091168679178600522401)
def q11EdgeS001G034082P08LogP4 : Rat := ((318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761 : Rat) / 127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201)
def q11EdgeS001G034082P08LogP5 : Rat := ((42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049 : Rat) / 429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001)
def q11EdgeS001G034082P08LogP6 : Rat := ((5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241 : Rat) / 1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801)
theorem q11EdgeS001G034082P08LogH6_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 6 0 = q11EdgeS001G034082P08LogH6 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P08LogH5_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 5 1 = q11EdgeS001G034082P08LogH5 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3361674504359063842200801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH6)) = q11EdgeS001G034082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 5 0 q11EdgeS001G034082P08LogH6 q11EdgeS001G034082P08LogH5 q11EdgeS001G034082P08LogH6_exact hBridge32
theorem q11EdgeS001G034082P08LogH4_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 4 2 = q11EdgeS001G034082P08LogH4 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH4 = N3.frac (4242330052143110239859188) (36978419547949702264208811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (1 : Int) * (36978419547949702264208811 : Int) = (133616769037587766058209 : Int) * 3361674504359063842200801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH5) = N3.frac (133616769037587766058209) (36978419547949702264208811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36978419547949702264208811 + (133616769037587766058209 : Int) * 9) * (36978419547949702264208811 : Int) = (4242330052143110239859188 : Int) * 9 * 36978419547949702264208811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH5)) = N3.frac (4242330052143110239859188) (36978419547949702264208811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4242330052143110239859188 : Int) * 36978419547949702264208811 = (4242330052143110239859188 : Int) * 36978419547949702264208811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH5)) = q11EdgeS001G034082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 4 1 q11EdgeS001G034082P08LogH5 q11EdgeS001G034082P08LogH4 q11EdgeS001G034082P08LogH5_exact hBridge32
theorem q11EdgeS001G034082P08LogH3_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 3 3 = q11EdgeS001G034082P08LogH3 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH3 = N3.frac (128277335249144298355199110334403116280389055777655) (870165871440847330841673010285718548525870788203277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH4 = N3.frac (4242330052143110239859188) (36978419547949702264208811) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36978419547949702264208811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124309410205835332977381858612245506932267255457611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (4242330052143110239859188 : Int) * (124309410205835332977381858612245506932267255457611 : Int) = (566846434758423625402464531736801335445971474292 : Int) * 3361674504359063842200801 * 36978419547949702264208811 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH4) = N3.frac (566846434758423625402464531736801335445971474292) (124309410205835332977381858612245506932267255457611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124309410205835332977381858612245506932267255457611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (870165871440847330841673010285718548525870788203277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124309410205835332977381858612245506932267255457611 + (566846434758423625402464531736801335445971474292 : Int) * 7) * (870165871440847330841673010285718548525870788203277 : Int) = (128277335249144298355199110334403116280389055777655 : Int) * 7 * 124309410205835332977381858612245506932267255457611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH4)) = N3.frac (128277335249144298355199110334403116280389055777655) (870165871440847330841673010285718548525870788203277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (870165871440847330841673010285718548525870788203277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (870165871440847330841673010285718548525870788203277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128277335249144298355199110334403116280389055777655 : Int) * 870165871440847330841673010285718548525870788203277 = (128277335249144298355199110334403116280389055777655 : Int) * 870165871440847330841673010285718548525870788203277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH4)) = q11EdgeS001G034082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 3 2 q11EdgeS001G034082P08LogH4 q11EdgeS001G034082P08LogH3 q11EdgeS001G034082P08LogH4_exact hBridge32
theorem q11EdgeS001G034082P08LogH2_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 2 4 = q11EdgeS001G034082P08LogH2 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH2 = N3.frac (3010914439969793965543008927225501106793202988973307275568946350334697824352) (14626072122930416586992319574405397947802705075020427160099941483761201124385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH3 = N3.frac (128277335249144298355199110334403116280389055777655) (870165871440847330841673010285718548525870788203277) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (870165871440847330841673010285718548525870788203277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2925214424586083317398463914881079589560541015004085432019988296752240224877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (128277335249144298355199110334403116280389055777655 : Int) * (2925214424586083317398463914881079589560541015004085432019988296752240224877 : Int) = (17140003076742129628909002468884303446532394793844368709791610716491519895 : Int) * 3361674504359063842200801 * 870165871440847330841673010285718548525870788203277 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH3) = N3.frac (17140003076742129628909002468884303446532394793844368709791610716491519895) (2925214424586083317398463914881079589560541015004085432019988296752240224877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2925214424586083317398463914881079589560541015004085432019988296752240224877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14626072122930416586992319574405397947802705075020427160099941483761201124385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2925214424586083317398463914881079589560541015004085432019988296752240224877 + (17140003076742129628909002468884303446532394793844368709791610716491519895 : Int) * 5) * (14626072122930416586992319574405397947802705075020427160099941483761201124385 : Int) = (3010914439969793965543008927225501106793202988973307275568946350334697824352 : Int) * 5 * 2925214424586083317398463914881079589560541015004085432019988296752240224877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH3)) = N3.frac (3010914439969793965543008927225501106793202988973307275568946350334697824352) (14626072122930416586992319574405397947802705075020427160099941483761201124385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14626072122930416586992319574405397947802705075020427160099941483761201124385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14626072122930416586992319574405397947802705075020427160099941483761201124385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3010914439969793965543008927225501106793202988973307275568946350334697824352 : Int) * 14626072122930416586992319574405397947802705075020427160099941483761201124385 = (3010914439969793965543008927225501106793202988973307275568946350334697824352 : Int) * 14626072122930416586992319574405397947802705075020427160099941483761201124385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH3)) = q11EdgeS001G034082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 2 3 q11EdgeS001G034082P08LogH3 q11EdgeS001G034082P08LogH2 q11EdgeS001G034082P08LogH3_exact hBridge32
theorem q11EdgeS001G034082P08LogH1_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 1 5 = q11EdgeS001G034082P08LogH1 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH1 = N3.frac (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363) (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH2 = N3.frac (3010914439969793965543008927225501106793202988973307275568946350334697824352) (14626072122930416586992319574405397947802705075020427160099941483761201124385) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14626072122930416586992319574405397947802705075020427160099941483761201124385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (3010914439969793965543008927225501106793202988973307275568946350334697824352 : Int) * (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) = (402308659317381874862422164675272011728387906027509063671070054971394707367771200297084503289705568 : Int) * 3361674504359063842200801 * 14626072122930416586992319574405397947802705075020427160099941483761201124385 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH2) = N3.frac (402308659317381874862422164675272011728387906027509063671070054971394707367771200297084503289705568) (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 + (402308659317381874862422164675272011728387906027509063671070054971394707367771200297084503289705568 : Int) * 3) * (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) = (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363 : Int) * 3 * 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH2)) = N3.frac (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363) (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363 : Int) * 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 = (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363 : Int) * 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH2)) = q11EdgeS001G034082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 1 4 q11EdgeS001G034082P08LogH2 q11EdgeS001G034082P08LogH1 q11EdgeS001G034082P08LogH2_exact hBridge32
theorem q11EdgeS001G034082P08LogH0_exact : hsum (q11EdgeS001G034082P08LogY ^ 2) 0 6 = q11EdgeS001G034082P08LogH0 := by
  have hBridge1 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt2 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge6 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge8 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P08LogH0 = N3.frac (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252) (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P08LogH1 = N3.frac (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363) (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385) := rfl
  have hInt19 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133616769037587766058209 : Int) * (16791673244174724827981155612622371116083297335515745836618924443040651617891402205689461481338916363 : Int) * (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) = (2243649125621536288606849733663529332738765543769556324366104566759558817377715070009475990031639776202849565313272040573867 : Int) * 3361674504359063842200801 * 49168093754572028859356200343841297313064728288464710318843563164207770731570893016177130934147632385 := rfl
  have hBridge23 : ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH1) = N3.frac (2243649125621536288606849733663529332738765543769556324366104566759558817377715070009475990031639776202849565313272040573867) (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 + (2243649125621536288606849733663529332738765543769556324366104566759558817377715070009475990031639776202849565313272040573867 : Int) * 1) * (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) = (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252 : Int) * 1 * 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH1)) = N3.frac (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252) (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252 : Int) * 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 = (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252 : Int) * 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P08LogY ^ 2) * q11EdgeS001G034082P08LogH1)) = q11EdgeS001G034082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 0 5 q11EdgeS001G034082P08LogH1 q11EdgeS001G034082P08LogH0 q11EdgeS001G034082P08LogH1_exact hBridge32
theorem q11EdgeS001G034082P08LogP0_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P08LogP0 := by
  have hBridge1 : q11EdgeS001G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P08LogP1_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P08LogP1 := by
  have hBridge1 : q11EdgeS001G034082P08LogP1 = N3.frac (133616769037587766058209) (3361674504359063842200801) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133616769037587766058209 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP0 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133616769037587766058209 : Int) * 3361674504359063842200801 = (133616769037587766058209 : Int) * 3361674504359063842200801 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP0 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 0 q11EdgeS001G034082P08LogP0 q11EdgeS001G034082P08LogP1 q11EdgeS001G034082P08LogP0_exact hBridge19
theorem q11EdgeS001G034082P08LogP2_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P08LogP2 := by
  have hBridge1 : q11EdgeS001G034082P08LogP2 = N3.frac (17853440968044072710664345170688648545576287681) (11300855473257757543398350782931409721115205041601) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP1 = N3.frac (133616769037587766058209) (3361674504359063842200801) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11300855473257757543398350782931409721115205041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133616769037587766058209 : Int) * (133616769037587766058209 : Int) * (11300855473257757543398350782931409721115205041601 : Int) = (17853440968044072710664345170688648545576287681 : Int) * 3361674504359063842200801 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP1 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (17853440968044072710664345170688648545576287681) (11300855473257757543398350782931409721115205041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11300855473257757543398350782931409721115205041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11300855473257757543398350782931409721115205041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17853440968044072710664345170688648545576287681 : Int) * 11300855473257757543398350782931409721115205041601 = (17853440968044072710664345170688648545576287681 : Int) * 11300855473257757543398350782931409721115205041601 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP1 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 1 q11EdgeS001G034082P08LogP1 q11EdgeS001G034082P08LogP2 q11EdgeS001G034082P08LogP1_exact hBridge19
theorem q11EdgeS001G034082P08LogP3_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P08LogP3 := by
  have hBridge1 : q11EdgeS001G034082P08LogP3 = N3.frac (2385519098353352207640926673252485262870588651377700068691560775623329) (37989797721897185940239791102351682981305727467585525091168679178600522401) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP2 = N3.frac (17853440968044072710664345170688648545576287681) (11300855473257757543398350782931409721115205041601) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (11300855473257757543398350782931409721115205041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37989797721897185940239791102351682981305727467585525091168679178600522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17853440968044072710664345170688648545576287681 : Int) * (133616769037587766058209 : Int) * (37989797721897185940239791102351682981305727467585525091168679178600522401 : Int) = (2385519098353352207640926673252485262870588651377700068691560775623329 : Int) * 11300855473257757543398350782931409721115205041601 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP2 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (2385519098353352207640926673252485262870588651377700068691560775623329) (37989797721897185940239791102351682981305727467585525091168679178600522401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37989797721897185940239791102351682981305727467585525091168679178600522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37989797721897185940239791102351682981305727467585525091168679178600522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2385519098353352207640926673252485262870588651377700068691560775623329 : Int) * 37989797721897185940239791102351682981305727467585525091168679178600522401 = (2385519098353352207640926673252485262870588651377700068691560775623329 : Int) * 37989797721897185940239791102351682981305727467585525091168679178600522401 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP2 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 2 q11EdgeS001G034082P08LogP2 q11EdgeS001G034082P08LogP3 q11EdgeS001G034082P08LogP2_exact hBridge19
theorem q11EdgeS001G034082P08LogP4_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P08LogP4 := by
  have hBridge1 : q11EdgeS001G034082P08LogP4 = N3.frac (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761) (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP3 = N3.frac (2385519098353352207640926673252485262870588651377700068691560775623329) (37989797721897185940239791102351682981305727467585525091168679178600522401) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (37989797721897185940239791102351682981305727467585525091168679178600522401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2385519098353352207640926673252485262870588651377700068691560775623329 : Int) * (133616769037587766058209 : Int) * (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 : Int) = (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761 : Int) * 37989797721897185940239791102351682981305727467585525091168679178600522401 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP3 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761) (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761 : Int) * 127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 = (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761 : Int) * 127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP3 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 3 q11EdgeS001G034082P08LogP3 q11EdgeS001G034082P08LogP4 q11EdgeS001G034082P08LogP3_exact hBridge19
theorem q11EdgeS001G034082P08LogP5_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P08LogP5 := by
  have hBridge1 : q11EdgeS001G034082P08LogP5 = N3.frac (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049) (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP4 = N3.frac (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761) (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318745354399434476100293203538356644516827296427737771006319071014130037911376255781272357761 : Int) * (133616769037587766058209 : Int) * (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 : Int) = (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049 : Int) * 127709334427459815219107013880107265748220073476531715113879384842098105796288033808252288140643201 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP4 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049) (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049 : Int) * 429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 = (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049 : Int) * 429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP4 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 4 q11EdgeS001G034082P08LogP4 q11EdgeS001G034082P08LogP5 q11EdgeS001G034082P08LogP4_exact hBridge19
theorem q11EdgeS001G034082P08LogP6_exact : (q11EdgeS001G034082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P08LogP6 := by
  have hBridge1 : q11EdgeS001G034082P08LogP6 = N3.frac (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241) (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801) := rfl
  have hBridge2 : q11EdgeS001G034082P08LogP5 = N3.frac (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049) (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001) := rfl
  have hBridge3 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hInt4 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge8 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge10 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge9.trans hBridge8
  have hInt11 : (429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42589724400593295937035759763681677295332118143087452342344676195698902686688933004056617970082807247560834598910049 : Int) * (133616769037587766058209 : Int) * (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 : Int) = (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241 : Int) * 429317213513456902611053975823881702619694454092873632359233897992685312494658504657307534341879206324448555813167537404001 * 3361674504359063842200801 := rfl
  have hBridge15 : (q11EdgeS001G034082P08LogP5 * (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241) (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241 : Int) * 1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 = (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241 : Int) * 1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 := rfl
  have hBridge19 : (q11EdgeS001G034082P08LogP5 * (q11EdgeS001G034082P08LogY ^ 2)) = q11EdgeS001G034082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08LogY ^ 2) 5 q11EdgeS001G034082P08LogP5 q11EdgeS001G034082P08LogP6 q11EdgeS001G034082P08LogP5_exact hBridge19
def q11EdgeS001G034082P08LogPositive : QI := ⟨((79440056237 : Rat) / 274877906944), ((317760228551 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P08LogPositive_exact : logPos q11EdgeS001G034082P08LogArgument q11EdgeS001G034082P08LogK = q11EdgeS001G034082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P08LogArgument q11EdgeS001G034082P08LogK q11EdgeS001G034082P08LogDown q11EdgeS001G034082P08LogUp q11EdgeS001G034082P08LogY q11EdgeS001G034082P08LogH0 q11EdgeS001G034082P08LogP6 q11EdgeS001G034082P08LogPositive
    q11EdgeS001G034082P08LogDown_exact q11EdgeS001G034082P08LogUp_exact q11EdgeS001G034082P08LogY_exact q11EdgeS001G034082P08LogH0_exact q11EdgeS001G034082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08LogDown = N3.frac (733975351823) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P08LogUp = N3.frac (45873459489) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G034082P08LogY = N3.frac (-365536275953) (1833486979599) := rfl
  have hBridge7 : q11EdgeS001G034082P08LogH0 = N3.frac (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252) (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385) := rfl
  have hBridge8 : q11EdgeS001G034082P08LogP6 = N3.frac (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241) (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733975351823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733975351822 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833486979599 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833486979598 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365536275953 : Int) * 1 < (0 : Int) * 1833486979599 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365536275952 rfl
  have hBridge16 : q11EdgeS001G034082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P08LogY) = N3.frac (365536275953) (1833486979599) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365536275953) (1833486979599))
  have hInt18 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365536275953 : Int) * (167530776328302443793862630425857984841321130369525904782671155293943404127821239363072876711655134211115543553382773941114252 : Int) * (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) = (-61238576086562682218677642723120878253745651627844909992420485913980213000831463836474673019721118350363582288296915841975756591373182156 : Int) * 1833486979599 * 165287127202680907505255780692194455508582364825756348458305050727183845310443524293063400721623494434912693988069501900540385 := rfl
  have hBridge22 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0) = N3.frac (-61238576086562682218677642723120878253745651627844909992420485913980213000831463836474673019721118350363582288296915841975756591373182156) (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-61238576086562682218677642723120878253745651627844909992420485913980213000831463836474673019721118350363582288296915841975756591373182156 : Int) * (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) = (-122477152173125364437355285446241756507491303255689819984840971827960426001662927672949346039442236700727164576593831683951513182746364312 : Int) * 1 * 303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) = N3.frac (-122477152173125364437355285446241756507491303255689819984840971827960426001662927672949346039442236700727164576593831683951513182746364312) (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2646133752833313483470588875761671168545982704531137677590525416868891141629097397786021804723767423064818169853881702343165006780417384387593895940163766254799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365536275953 : Int) * (5690701368608590483420641993567535299531333132954228369156290458791680167426036353378981541265436675112861084914742517753484398028489042241 : Int) * (2646133752833313483470588875761671168545982704531137677590525416868891141629097397786021804723767423064818169853881702343165006780417384387593895940163766254799 : Int) = (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 1833486979599 * 1443224730950664618617474659038636045738637183489751963316323061186252159349822333445367886078667406398688361462897181462279473916303159910102804801 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) = N3.frac (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673) (2646133752833313483470588875761671168545982704531137677590525416868891141629097397786021804723767423064818169853881702343165006780417384387593895940163766254799) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833486979599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365536275953 : Int) * (-365536275953 : Int) * (3361674504359063842200801 : Int) = (133616769037587766058209 : Int) * 1833486979599 * 1833486979599 := rfl
  have hBridge37 : (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) = N3.frac (133616769037587766058209) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P08LogY ^ 2) = (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogY) := pow_two q11EdgeS001G034082P08LogY
  have hBridge39 : (q11EdgeS001G034082P08LogY ^ 2) = N3.frac (133616769037587766058209) (3361674504359063842200801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3361674504359063842200801 - (133616769037587766058209 : Int) * 1) * (3361674504359063842200801 : Int) = (3228057735321476076142592 : Int) * 1 * 3361674504359063842200801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2)) = N3.frac (3228057735321476076142592) (3361674504359063842200801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2646133752833313483470588875761671168545982704531137677590525416868891141629097397786021804723767423064818169853881702343165006780417384387593895940163766254799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3361674504359063842200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2540957644308700280154005022516610525939302805620260983712226178196346097051666397187486377900656524879966504197114450801944793523706398146760974740539580612608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228057735321476076142592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 3361674504359063842200801 * (2540957644308700280154005022516610525939302805620260983712226178196346097051666397187486377900656524879966504197114450801944793523706398146760974740539580612608 : Int) = (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 2646133752833313483470588875761671168545982704531137677590525416868891141629097397786021804723767423064818169853881702343165006780417384387593895940163766254799 * (3228057735321476076142592 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))) = N3.frac (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673) (2540957644308700280154005022516610525939302805620260983712226178196346097051666397187486377900656524879966504197114450801944793523706398146760974740539580612608) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2540957644308700280154005022516610525939302805620260983712226178196346097051666397187486377900656524879966504197114450801944793523706398146760974740539580612608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * (1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 : Int) = (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 1 * 2540957644308700280154005022516610525939302805620260983712226178196346097051666397187486377900656524879966504197114450801944793523706398146760974740539580612608 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2)))) = N3.frac (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673) (1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G034082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G034082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G034082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((45873459489 : Int) * 1099511627776 - (733975351823 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733975351823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733975351823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733975351823 : Int) = (1 : Int) * 1099511627776 * (733975351823 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) / q11EdgeS001G034082P08LogDown) = N3.frac (1) (733975351823) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-122477152173125364437355285446241756507491303255689819984840971827960426001662927672949346039442236700727164576593831683951513182746364312 : Int) * 1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 - (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615) * (69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720 : Int) = (-28240237148166025799474214001666306595610527781355927301271577957483301885982657801756503874017193890606020334784932186153225168996077967133997968516383102185351 : Int) * 303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 * 1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) = N3.frac (-28240237148166025799474214001666306595610527781355927301271577957483301885982657801756503874017193890606020334784932186153225168996077967133997968516383102185351) (69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28240237148166025799474214001666306595610527781355927301271577957483301885982657801756503874017193890606020334784932186153225168996077967133997968516383102185351 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720) * (6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000 : Int) = (1925883063925877874694121145921800503085510790304637861980034129084298609455213277134394140272287416599473832029456248546894624103552987467874262644749351515231635202437451049 : Int) * 69876335218489257704235138119206789463330827154557177052086219900399517668920825922655875392268054434199078865420647397053481821901925949035926805364838466846720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogK : Rat) * L2.lo)) = N3.frac (1925883063925877874694121145921800503085510790304637861980034129084298609455213277134394140272287416599473832029456248546894624103552987467874262644749351515231635202437451049) (6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-122477152173125364437355285446241756507491303255689819984840971827960426001662927672949346039442236700727164576593831683951513182746364312 : Int) * 1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 + (2080157785841824502594017463137122634191553899657528859266094942930696576620760866185749220658095917295101596954750286447479674545021859700242849530673 : Int) * 303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615) * (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) = (-9413412306449556452291172905441461883509012673428332779647801146070952721202011457824269531194926539405156477441252173710231219924437922393864467163223217937107 : Int) * 303051795621439126997195711559266353745605067506692705255517087644750787101431537847157596296100857819143860595449716780510180599570605615 * 1270478822154350140077002511258305262969651402810130491856113089098173048525833198593743188950328262439983252098557225400972396761853199073380487370269790306304 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) = N3.frac (-9413412306449556452291172905441461883509012673428332779647801146070952721202011457824269531194926539405156477441252173710231219924437922393864467163223217937107) (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733975351823 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-9413412306449556452291172905441461883509012673428332779647801146070952721202011457824269531194926539405156477441252173710231219924437922393864467163223217937107 : Int) * 733975351823 + (1 : Int) * 23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240) * (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) = (-9413412306417822264376490219345425403146748337456601497516342283010979522817167382019721701195102615652934637187671525750419815856238214700266980284519334550227 : Int) * 23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 * 733975351823 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) / q11EdgeS001G034082P08LogDown)) = N3.frac (-9413412306417822264376490219345425403146748337456601497516342283010979522817167382019721701195102615652934637187671525750419815856238214700266980284519334550227) (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-9413412306417822264376490219345425403146748337456601497516342283010979522817167382019721701195102615652934637187671525750419815856238214700266980284519334550227 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240) * (2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000 : Int) = (641961028585560232472968019673331530479063782108627608802211907863359307659922887434720452257866775864028009654851812238669413691611472584450649825876044738390006953737747357 : Int) * 23292111739496419234745046039735596487776942384852392350695406633466505889640275307551958464089351478066359621806882465684493940633975316345308935121612822282240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) / q11EdgeS001G034082P08LogDown)) + ((q11EdgeS001G034082P08LogK : Rat) * L2.hi)) = N3.frac (641961028585560232472968019673331530479063782108627608802211907863359307659922887434720452257866775864028009654851812238669413691611472584450649825876044738390006953737747357) (2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317760224948 : Int) * 6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000 ≤ (1925883063925877874694121145921800503085510790304637861980034129084298609455213277134394140272287416599473832029456248546894624103552987467874262644749351515231635202437451049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1304103473447240651416910997309804288361606770731827324575701003184460625598550387834678449589304875603880865040327353050110442202700930863785784408305423122225085710308737024 rfl
  have hInt115 : (1925883063925877874694121145921800503085510790304637861980034129084298609455213277134394140272287416599473832029456248546894624103552987467874262644749351515231635202437451049 : Int) * 1099511627776 < ((317760224948 : Int)+1) * 6663926622246671457694543659134558626492579188781469063957807531394912497417528717294299639918141787929447065870346774773929769697373003867714577232822272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5359823148799430806277632661824754338130972418049641739382106528210451871818978329459621190328836912325566200830019421723819327494672073003928792824516848877774914289691262975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogK : Rat) * L2.lo))) = N3.frac (317760224948) 1099511627776 := root129_rdn_cert (317760224948 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317760228551 : Int)-1) * 2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000 < (641961028585560232472968019673331530479063782108627608802211907863359307659922887434720452257866775864028009654851812238669413691611472584450649825876044738390006953737747357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353985803986091490832394734722093519393059218205397533146494723840462740779171004042180623684142097634128070629826260178568150017392274233863678095041423236149723910511788031 rfl
  have hInt119 : (641961028585560232472968019673331530479063782108627608802211907863359307659922887434720452257866775864028009654851812238669413691611472584450649825876044738390006953737747357 : Int) * 1099511627776 ≤ (317760228551 : Int) * 2221308874082223819231514553044852875497526396260489687985935843798304165805842905764766546639380595976482355290115591591309923232457667955904859077607424000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1867323070096132328399119818322759356104467178055092154839441119957841425026671901722585922955238498342354284660289331412741773215065393722041180982566000763850276089488211968 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) / q11EdgeS001G034082P08LogDown)) + ((q11EdgeS001G034082P08LogK : Rat) * L2.hi))) = N3.frac (317760228551) 1099511627776 := root129_rup_cert (317760228551 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P08LogPositive.lo = N3.frac (79440056237) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G034082P08LogPositive.hi = N3.frac (317760228551) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317760224948 : Int) * 274877906944 = (79440056237 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogK : Rat) * L2.lo))) = q11EdgeS001G034082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317760228551 : Int) * 1099511627776 = (317760228551 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P08LogY * q11EdgeS001G034082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P08LogY) * q11EdgeS001G034082P08LogP6) / ((1 : Rat) - (q11EdgeS001G034082P08LogY ^ 2))))) + ((q11EdgeS001G034082P08LogUp - q11EdgeS001G034082P08LogDown) / q11EdgeS001G034082P08LogDown)) + ((q11EdgeS001G034082P08LogK : Rat) * L2.hi))) = q11EdgeS001G034082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P08LogValue : QI := ⟨((79440056237 : Rat) / 274877906944), ((317760228551 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P08LogValue_exact : logI q11EdgeS001G034082P08LogArgument = q11EdgeS001G034082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P08LogArgument q11EdgeS001G034082P08LogK q11EdgeS001G034082P08LogPositive q11EdgeS001G034082P08LogValue q11EdgeS001G034082P08LogK_exact q11EdgeS001G034082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08LogArgument = N3.frac (53753801588223292700385791795476018703041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (53753801588223292700385791795476018703041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53753801588223292700385791795476018703040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P08LogPositive.lo = N3.frac (79440056237) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G034082P08LogPositive.hi = N3.frac (317760228551) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082P08LogValue.lo = N3.frac (79440056237) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G034082P08LogValue.hi = N3.frac (317760228551) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79440056237 : Int) * 274877906944 = (79440056237 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G034082P08LogPositive.lo = q11EdgeS001G034082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317760228551 : Int) * 1099511627776 = (317760228551 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082P08LogPositive.hi = q11EdgeS001G034082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P08AtanMagnitude : Rat := ((32909093721720957097 : Rat) / 3742714170000000000)
def q11EdgeS001G034082P08AtanReduced : Rat := ((3742714170000000000 : Rat) / 32909093721720957097)
def q11EdgeS001G034082P08AtanRatio : Rat := ((3742714170000000000 : Rat) / 32909093721720957097)
def q11EdgeS001G034082P08AtanDown : Rat := ((125046219265 : Rat) / 1099511627776)
def q11EdgeS001G034082P08AtanUp : Rat := ((62523109633 : Rat) / 549755813888)
def q11EdgeS001G034082P08AtanIndex : Nat := 0
theorem q11EdgeS001G034082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P08AtanArgument = q11EdgeS001G034082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P08AtanArgument = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3742714170000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742714169999999999 rfl
  have hInt5 : (0 : Int) * 3742714170000000000 ≤ (32909093721720957097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32909093721720957097 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P08AtanMagnitude = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hInt8 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32909093721720957097 : Int) * 3742714170000000000 = (32909093721720957097 : Int) * 3742714170000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P08AtanArgument = q11EdgeS001G034082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P08AtanMagnitude = q11EdgeS001G034082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P08AtanMagnitude = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3742714170000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742714169999999999 rfl
  have hInt5 : (1 : Int) * 3742714170000000000 < (32909093721720957097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29166379551720957096 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3742714170000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3742714170000000000 * (32909093721720957097 : Int) = (3742714170000000000 : Int) * 1 * (32909093721720957097 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P08AtanMagnitude) = N3.frac (3742714170000000000) (32909093721720957097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P08AtanReduced = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hInt14 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3742714170000000000 : Int) * 32909093721720957097 = (3742714170000000000 : Int) * 32909093721720957097 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P08AtanMagnitude) = q11EdgeS001G034082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P08AtanIndex_exact : atIdx q11EdgeS001G034082P08AtanReduced = q11EdgeS001G034082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P08AtanReduced = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32909093721720957097 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32909093721720957096 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3742714170000000000 : Int) * 8 < (1 : Int) * 32909093721720957097 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2967380361720957096 rfl
  have hBridge13 : q11EdgeS001G034082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P08AtanIndex]
theorem q11EdgeS001G034082P08AtanRatio_exact : (q11EdgeS001G034082P08AtanReduced - (q11EdgeS001G034082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P08AtanReduced * ((q11EdgeS001G034082P08AtanIndex : Rat) / 4)) = q11EdgeS001G034082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P08AtanReduced = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3742714170000000000 : Int) * 1 - (0 : Int) * 32909093721720957097) * (32909093721720957097 : Int) = (3742714170000000000 : Int) * 32909093721720957097 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P08AtanReduced - ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (3742714170000000000) (32909093721720957097) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3742714170000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32909093721720957097 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P08AtanReduced * ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P08AtanReduced * ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3742714170000000000 : Int) * 1 * (32909093721720957097 : Int) = (3742714170000000000 : Int) * 32909093721720957097 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P08AtanReduced - ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P08AtanReduced * ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3742714170000000000) (32909093721720957097) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P08AtanRatio = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hInt35 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32909093721720957097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3742714170000000000 : Int) * 32909093721720957097 = (3742714170000000000 : Int) * 32909093721720957097 := rfl
  have hBridge38 : ((q11EdgeS001G034082P08AtanReduced - ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P08AtanReduced * ((q11EdgeS001G034082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P08AtanDown_exact : rdn q11EdgeS001G034082P08AtanRatio = q11EdgeS001G034082P08AtanDown := by
  have hBridge1 : q11EdgeS001G034082P08AtanRatio = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hInt2 : 0 < (32909093721720957097 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125046219265 : Int) * 32909093721720957097 ≤ (3742714170000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18247091622880126295 rfl
  have hInt4 : (3742714170000000000 : Int) * 1099511627776 < ((125046219265 : Int)+1) * 32909093721720957097 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14662002098840830801 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P08AtanRatio) = N3.frac (125046219265) 1099511627776 := root129_rdn_cert (125046219265 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125046219265 : Int) * 1099511627776 = (125046219265 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P08AtanRatio) = q11EdgeS001G034082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P08AtanUp_exact : rup q11EdgeS001G034082P08AtanRatio = q11EdgeS001G034082P08AtanUp := by
  have hBridge1 : q11EdgeS001G034082P08AtanRatio = N3.frac (3742714170000000000) (32909093721720957097) := rfl
  have hInt2 : 0 < (32909093721720957097 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125046219266 : Int)-1) * 32909093721720957097 < (3742714170000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18247091622880126294 rfl
  have hInt4 : (3742714170000000000 : Int) * 1099511627776 ≤ (125046219266 : Int) * 32909093721720957097 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14662002098840830802 rfl
  have hBridge5 : (rup q11EdgeS001G034082P08AtanRatio) = N3.frac (125046219266) 1099511627776 := root129_rup_cert (125046219266 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P08AtanUp = N3.frac (62523109633) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125046219266 : Int) * 549755813888 = (62523109633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P08AtanRatio) = q11EdgeS001G034082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P08AtanH0 : Rat := ((161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963 : Rat) / (63 * 2 ^ 400))
def q11EdgeS001G034082P08AtanH1 : Rat := ((44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261 : Rat) / (63 * 2 ^ 320))
def q11EdgeS001G034082P08AtanH2 : Rat := ((110293222651593911905469371058082779784137725665358751178037567054025073263 : Rat) / (315 * 2 ^ 240))
def q11EdgeS001G034082P08AtanH3 : Rat := ((13022591003110081642865192990450389920932765287709 : Rat) / (63 * 2 ^ 160))
def q11EdgeS001G034082P08AtanH4 : Rat := ((1196132273017153346136901 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G034082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P08AtanP1 : Rat := ((15636556952470457140225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082P08AtanP2 : Rat := ((244501913327852190037427855109188685313050625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082P08AtanP3 : Rat := ((3823168092738956288281929822172544600840946610684000255908148890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082P08AtanP4 : Rat := ((59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082P08AtanP5 : Rat := ((934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082P08AtanP6 : Rat := ((14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082P08AtanH6_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 6 0 = q11EdgeS001G034082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P08AtanH5_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 5 1 = q11EdgeS001G034082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15636556952470457140225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH6)) = q11EdgeS001G034082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 5 0 q11EdgeS001G034082P08AtanH6 q11EdgeS001G034082P08AtanH5 q11EdgeS001G034082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ca7f7dc201d64c65 : q11EdgeS001G034082P08AtanH4 = N3.frac (1196132273017153346136901) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanH4_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 4 2 = q11EdgeS001G034082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH4 = N3.frac (1196132273017153346136901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca7f7dc201d64c65
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-15636556952470457140225 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-1421505177497314285475 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH5) = N3.frac (-1421505177497314285475) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-1421505177497314285475 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1196132273017153346136901 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH5)) = N3.frac (1196132273017153346136901) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1196132273017153346136901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1196132273017153346136901 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH5)) = q11EdgeS001G034082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 4 1 q11EdgeS001G034082P08AtanH5 q11EdgeS001G034082P08AtanH4 q11EdgeS001G034082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d7a969d109b327db : q11EdgeS001G034082P08AtanH3 = N3.frac (13022591003110081642865192990450389920932765287709) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanH3_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 3 3 = q11EdgeS001G034082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH3 = N3.frac (13022591003110081642865192990450389920932765287709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7a969d109b327db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH4 = N3.frac (1196132273017153346136901) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ca7f7dc201d64c65
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-15636556952470457140225 : Int) * (1196132273017153346136901 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-18703390409720660138281500570879607995803942725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH4) = N3.frac (-18703390409720660138281500570879607995803942725) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-18703390409720660138281500570879607995803942725 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13022591003110081642865192990450389920932765287709 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH4)) = N3.frac (13022591003110081642865192990450389920932765287709) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13022591003110081642865192990450389920932765287709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13022591003110081642865192990450389920932765287709 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH4)) = q11EdgeS001G034082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 3 2 q11EdgeS001G034082P08AtanH4 q11EdgeS001G034082P08AtanH3 q11EdgeS001G034082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ab16b4cc60e7212 : q11EdgeS001G034082P08AtanH2 = N3.frac (110293222651593911905469371058082779784137725665358751178037567054025073263) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanH2_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 2 4 = q11EdgeS001G034082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH2 = N3.frac (110293222651593911905469371058082779784137725665358751178037567054025073263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ab16b4cc60e7212
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH3 = N3.frac (13022591003110081642865192990450389920932765287709) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d7a969d109b327db
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15636556952470457140225 : Int) * (13022591003110081642865192990450389920932765287709 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-203628485888860171655674297744217342598751967561048636724724725481994525 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH3) = N3.frac (-203628485888860171655674297744217342598751967561048636724724725481994525) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-203628485888860171655674297744217342598751967561048636724724725481994525 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (110293222651593911905469371058082779784137725665358751178037567054025073263 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH3)) = N3.frac (110293222651593911905469371058082779784137725665358751178037567054025073263) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (110293222651593911905469371058082779784137725665358751178037567054025073263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (110293222651593911905469371058082779784137725665358751178037567054025073263 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH3)) = q11EdgeS001G034082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 2 3 q11EdgeS001G034082P08AtanH3 q11EdgeS001G034082P08AtanH2 q11EdgeS001G034082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4b677f83983a48f5 : q11EdgeS001G034082P08AtanH1 = N3.frac (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261) (((63 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanH1_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 1 5 = q11EdgeS001G034082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH1 = N3.frac (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b677f83983a48f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH2 = N3.frac (110293222651593911905469371058082779784137725665358751178037567054025073263) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ab16b4cc60e7212
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15636556952470457140225 : Int) * (110293222651593911905469371058082779784137725665358751178037567054025073263 : Int) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (-344921251492630578240242144834879917373891764105339616708208354452735764507345057683751417860835 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH2) = N3.frac (-344921251492630578240242144834879917373891764105339616708208354452735764507345057683751417860835) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 320 : Nat) : Int) + (-344921251492630578240242144834879917373891764105339616708208354452735764507345057683751417860835 : Int) * 3) * (((63 * 2 ^ 320 : Nat) : Int) : Int) = (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261 : Int) * 3 * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH2)) = N3.frac (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261) (((63 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261 : Int) * ((63 * 2 ^ 320 : Nat) : Int) = (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261 : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH2)) = q11EdgeS001G034082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 1 4 q11EdgeS001G034082P08AtanH2 q11EdgeS001G034082P08AtanH1 q11EdgeS001G034082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1287d841361c5919 : q11EdgeS001G034082P08AtanH0 = N3.frac (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963) (((63 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanH0_exact : hsum (-q11EdgeS001G034082P08AtanDown ^ 2) 0 6 = q11EdgeS001G034082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge8 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (-15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P08AtanH0 = N3.frac (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1287d841361c5919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P08AtanH1 = N3.frac (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261) (((63 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b677f83983a48f5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-15636556952470457140225 : Int) * (44510806502846481152055213684725714489282903205384368552179665409813878476886106492798452407807261 : Int) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (-695995760882151379383343409474743666321981054013043912969705737767834999602935009709931495355776530542711241473050173725 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH1) = N3.frac (-695995760882151379383343409474743666321981054013043912969705737767834999602935009709931495355776530542711241473050173725) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 400 : Nat) : Int) + (-695995760882151379383343409474743666321981054013043912969705737767834999602935009709931495355776530542711241473050173725 : Int) * 1) * (((63 * 2 ^ 400 : Nat) : Int) : Int) = (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963 : Int) * 1 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH1)) = N3.frac (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963) (((63 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) = (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963 : Int) * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P08AtanDown ^ 2)) * q11EdgeS001G034082P08AtanH1)) = q11EdgeS001G034082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P08AtanDown ^ 2) 0 5 q11EdgeS001G034082P08AtanH1 q11EdgeS001G034082P08AtanH0 q11EdgeS001G034082P08AtanH1_exact hBridge33
theorem q11EdgeS001G034082P08AtanP0_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0aeea528c087ec5e : q11EdgeS001G034082P08AtanP1 = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP1_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP1 = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0aeea528c087ec5e
  have hBridge2 : q11EdgeS001G034082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP0 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15636556952470457140225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15636556952470457140225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP0 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 0 q11EdgeS001G034082P08AtanP0 q11EdgeS001G034082P08AtanP1 q11EdgeS001G034082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_457e38e28e361fef : q11EdgeS001G034082P08AtanP2 = N3.frac (244501913327852190037427855109188685313050625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP2_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP2 = N3.frac (244501913327852190037427855109188685313050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_457e38e28e361fef
  have hBridge2 : q11EdgeS001G034082P08AtanP1 = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0aeea528c087ec5e
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15636556952470457140225 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (244501913327852190037427855109188685313050625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP1 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (244501913327852190037427855109188685313050625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (244501913327852190037427855109188685313050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (244501913327852190037427855109188685313050625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP1 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 1 q11EdgeS001G034082P08AtanP1 q11EdgeS001G034082P08AtanP2 q11EdgeS001G034082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b8d60d0ddbaceb7e : q11EdgeS001G034082P08AtanP3 = N3.frac (3823168092738956288281929822172544600840946610684000255908148890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP3_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP3 = N3.frac (3823168092738956288281929822172544600840946610684000255908148890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8d60d0ddbaceb7e
  have hBridge2 : q11EdgeS001G034082P08AtanP2 = N3.frac (244501913327852190037427855109188685313050625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_457e38e28e361fef
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (244501913327852190037427855109188685313050625 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3823168092738956288281929822172544600840946610684000255908148890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP2 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (3823168092738956288281929822172544600840946610684000255908148890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3823168092738956288281929822172544600840946610684000255908148890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3823168092738956288281929822172544600840946610684000255908148890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP2 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 2 q11EdgeS001G034082P08AtanP2 q11EdgeS001G034082P08AtanP3 q11EdgeS001G034082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0bd4a6371bc49d2f : q11EdgeS001G034082P08AtanP4 = N3.frac (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP4_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP4 = N3.frac (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bd4a6371bc49d2f
  have hBridge2 : q11EdgeS001G034082P08AtanP3 = N3.frac (3823168092738956288281929822172544600840946610684000255908148890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b8d60d0ddbaceb7e
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3823168092738956288281929822172544600840946610684000255908148890625 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP3 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP3 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 3 q11EdgeS001G034082P08AtanP3 q11EdgeS001G034082P08AtanP4 q11EdgeS001G034082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f996ebcc5b3ee59d : q11EdgeS001G034082P08AtanP5 = N3.frac (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP5_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP5 = N3.frac (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f996ebcc5b3ee59d
  have hBridge2 : q11EdgeS001G034082P08AtanP4 = N3.frac (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0bd4a6371bc49d2f
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (59781185620980544398268362859704623404493006900974637549234645800711147262356943812890625 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP4 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP4 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 4 q11EdgeS001G034082P08AtanP4 q11EdgeS001G034082P08AtanP5 q11EdgeS001G034082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb8cadd88b706649 : q11EdgeS001G034082P08AtanP6 = N3.frac (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanP6_exact : (q11EdgeS001G034082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P08AtanP6 = N3.frac (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb8cadd88b706649
  have hBridge2 : q11EdgeS001G034082P08AtanP5 = N3.frac (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f996ebcc5b3ee59d
  have hBridge3 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (125046219265 : Int) * (125046219265 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15636556952470457140225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P08AtanDown ^ 2) = (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanDown) := pow_two q11EdgeS001G034082P08AtanDown
  have hBridge10 : (q11EdgeS001G034082P08AtanDown ^ 2) = N3.frac (15636556952470457140225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (934771913648670254193994223713545907195136275107907327788808960821036330369996609295255575138758530928212890625 : Int) * (15636556952470457140225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P08AtanP5 * (q11EdgeS001G034082P08AtanDown ^ 2)) = N3.frac (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P08AtanP5 * (q11EdgeS001G034082P08AtanDown ^ 2)) = q11EdgeS001G034082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P08AtanDown ^ 2) 5 q11EdgeS001G034082P08AtanP5 q11EdgeS001G034082P08AtanP6 q11EdgeS001G034082P08AtanP5_exact hBridge19
def q11EdgeS001G034082P08AtanSeries : QI := ⟨((318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Rat) / (819 * 2 ^ 520)), ((318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G034082P08AtanShifted : QI := ⟨((318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Rat) / (819 * 2 ^ 520)), ((318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Rat) / (819 * 2 ^ 520))⟩
def q11EdgeS001G034082P08AtanPositive : QI := ⟨((390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Rat) / (78105926513671875 * 2 ^ 520)), ((390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS001G034082P08AtanValue : QI := ⟨((200324698487 : Rat) / 137438953472), ((801298793949 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_cfbacb81589a34d1 : q11EdgeS001G034082P08AtanSeries.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2d82b28d4716edf8 : q11EdgeS001G034082P08AtanSeries.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanSeries_exact : atser q11EdgeS001G034082P08AtanRatio = q11EdgeS001G034082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P08AtanRatio q11EdgeS001G034082P08AtanDown q11EdgeS001G034082P08AtanUp q11EdgeS001G034082P08AtanH0 q11EdgeS001G034082P08AtanP6 q11EdgeS001G034082P08AtanSeries
    q11EdgeS001G034082P08AtanDown_exact q11EdgeS001G034082P08AtanUp_exact q11EdgeS001G034082P08AtanH0_exact q11EdgeS001G034082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08AtanDown = N3.frac (125046219265) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P08AtanUp = N3.frac (62523109633) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P08AtanH0 = N3.frac (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963) (((63 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1287d841361c5919
  have hBridge7 : q11EdgeS001G034082P08AtanP6 = N3.frac (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb8cadd88b706649
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (125046219265 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125046219265 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((63 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt14 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt15 : (125046219265 : Int) * (161985746558593089768939564426715004416449483894228037395361833724292965187458060251957725761292906849919188592810041908963 : Int) * (((63 * 2 ^ 440 : Nat) : Int) : Int) = (20255705181970550673160644959836598465924785535833725232051035353900409681927892430257886921057371879844215304307411303042026466772195 : Int) * 1099511627776 * ((63 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) = N3.frac (20255705181970550673160644959836598465924785535833725232051035353900409681927892430257886921057371879844215304307411303042026466772195) (((63 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (125046219265 : Int) * (14616614265337228670030511588618019846581698630219209939524268478841915995958258033298853305004705661975122233855668626293418212890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) = N3.frac (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat)) = N3.frac (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : ((20255705181970550673160644959836598465924785535833725232051035353900409681927892430257886921057371879844215304307411303042026466772195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) - ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat))) = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((63 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt37 : ((20255705181970550673160644959836598465924785535833725232051035353900409681927892430257886921057371879844215304307411303042026466772195 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1827752352335285985440079686350452388065776747650541481112819065993994240903307187819336081650688346064128107829892545406668118075465543212890625 : Int) * ((63 * 2 ^ 440 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (318339384856933660149929902860375977856779325770542607444583309444994444803699530255523267080765146700272042008333412050903879415290371425513322965033682601535 : Int) * ((63 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) + ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat))) = N3.frac (318339384856933660149929902860375977856779325770542607444583309444994444803699530255523267080765146700272042008333412050903879415290371425513322965033682601535) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62523109633 : Int) * 1099511627776 - (125046219265 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082P08AtanUp - q11EdgeS001G034082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt47 : ((318339384856933660149929902860375977856779325770542607444583309444994444803699530255523267080765146700272042008333412050903879415290371425513322965033682601535 : Int) * 1099511627776 + (1 : Int) * ((819 * 2 ^ 520 : Nat) : Int)) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * ((819 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) + ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P08AtanUp - q11EdgeS001G034082P08AtanDown)) = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P08AtanSeries.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfbacb81589a34d1
  have hBridge52 : q11EdgeS001G034082P08AtanSeries.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d82b28d4716edf8
  have hInt53 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt54 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt55 : (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) - ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat))) = q11EdgeS001G034082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt58 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt59 : (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanH0) + ((q11EdgeS001G034082P08AtanDown * q11EdgeS001G034082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P08AtanUp - q11EdgeS001G034082P08AtanDown)) = q11EdgeS001G034082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_37ea93189da7a1e2 : q11EdgeS001G034082P08AtanShifted.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1938c1a674573488 : q11EdgeS001G034082P08AtanShifted.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanShifted_exact : atanS q11EdgeS001G034082P08AtanReduced = q11EdgeS001G034082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P08AtanReduced q11EdgeS001G034082P08AtanRatio q11EdgeS001G034082P08AtanIndex q11EdgeS001G034082P08AtanSeries q11EdgeS001G034082P08AtanShifted
    q11EdgeS001G034082P08AtanIndex_exact q11EdgeS001G034082P08AtanRatio_exact q11EdgeS001G034082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08AtanSeries.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cfbacb81589a34d1
  have hBridge5 : q11EdgeS001G034082P08AtanSeries.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d82b28d4716edf8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt8 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt9 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P08AtanSeries.lo) = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt13 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt14 : ((0 : Int) * ((819 * 2 ^ 520 : Nat) : Int) + (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * 1) * (((819 * 2 ^ 520 : Nat) : Int) : Int) = (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * 1 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P08AtanSeries.hi) = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P08AtanShifted.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ea93189da7a1e2
  have hBridge17 : q11EdgeS001G034082P08AtanShifted.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1938c1a674573488
  have hInt18 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt19 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt20 : (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P08AtanSeries.lo) = q11EdgeS001G034082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt23 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt24 : (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * ((819 * 2 ^ 520 : Nat) : Int) = (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P08AtanSeries.hi) = q11EdgeS001G034082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_00fac4dcca48bcbc : q11EdgeS001G034082P08AtanPositive.lo = N3.frac (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a33fec365f22b1f0 : q11EdgeS001G034082P08AtanPositive.hi = N3.frac (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P08AtanPositive_exact : atanP q11EdgeS001G034082P08AtanMagnitude = q11EdgeS001G034082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P08AtanMagnitude q11EdgeS001G034082P08AtanReduced q11EdgeS001G034082P08AtanShifted q11EdgeS001G034082P08AtanPositive
    q11EdgeS001G034082P08AtanReduced_exact q11EdgeS001G034082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08AtanMagnitude = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3742714170000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742714169999999999 rfl
  have hInt7 : (1 : Int) * 3742714170000000000 < (32909093721720957097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29166379551720957096 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P08AtanShifted.lo = N3.frac (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_37ea93189da7a1e2
  have hBridge24 : q11EdgeS001G034082P08AtanShifted.hi = N3.frac (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679) (((819 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1938c1a674573488
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (318339384859490372212638700497877505987979928974950709323425920817548094353632709709616655123643677398681041932713310307492311439441743317594660070699534255679 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Int) * 100000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P08AtanShifted.hi) = N3.frac (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((819 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 819 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 818)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((819 * 2 ^ 520 : Nat) : Int) - (318339384856703363353535656826210527816299168769646319574379341218374229601384286981169450375099910353984055276729331909317312954569131242635814306588858382785 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Int) * 200000000000000000000 * ((819 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P08AtanShifted.lo) = N3.frac (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P08AtanPositive.lo = N3.frac (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fac4dcca48bcbc
  have hBridge46 : q11EdgeS001G034082P08AtanPositive.hi = N3.frac (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a33fec365f22b1f0
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P08AtanShifted.hi) = q11EdgeS001G034082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P08AtanShifted.lo) = q11EdgeS001G034082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P08AtanValue_exact : atanI q11EdgeS001G034082P08AtanArgument = q11EdgeS001G034082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P08AtanArgument q11EdgeS001G034082P08AtanMagnitude q11EdgeS001G034082P08AtanPositive q11EdgeS001G034082P08AtanValue
    q11EdgeS001G034082P08AtanMagnitude_exact q11EdgeS001G034082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08AtanArgument = N3.frac (32909093721720957097) (3742714170000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3742714170000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3742714169999999999 rfl
  have hInt7 : (0 : Int) * 3742714170000000000 ≤ (32909093721720957097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32909093721720957097 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P08AtanPositive.lo = N3.frac (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00fac4dcca48bcbc
  have hBridge10 : q11EdgeS001G034082P08AtanPositive.hi = N3.frac (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a33fec365f22b1f0
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1602597587896 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104955979745214976865147515022289914994898921361824695830946155931450326089926069593566058447190909055667255873058320336692564242769177712621127792683183563646613522703450112 rfl
  have hInt13 : (390756662811539337534017089482988214829867056637490964734942638682912508983983088695921984361047170010995828608904779601237432252935486766240009211061663285410869653754749937 : Int) * 1099511627776 < ((1602597587896 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 163134711041479042288932721147890455571644062209102310427735407115623031835616776451373762114300641414990363556988849478962329068338835978446478616886710836353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P08AtanPositive.lo) = N3.frac (1602597587896) 1099511627776 := root129_rdn_cert (1602597587896 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1602597587898 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 129104350576648428909605744195674440850009173306237090506305922533548704842446831617508571468235835331149894529799961971957524085228857576145060370802373136898041201645584383 rfl
  have hInt17 : (390756662811805127412209868726532259473565386762481765817687785279460330274760637167480517497085994837371592265543717227073901205347774395538205339386181079171192732189318159 : Int) * 1099511627776 ≤ (1602597587898 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 138986340210045590244474491974505929716533810264689915752375640513524653083096014427431249093255715139507724900247207843697369225879156114922546038767521263101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS001G034082P08AtanPositive.hi) = N3.frac (1602597587898) 1099511627776 := root129_rup_cert (1602597587898 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P08AtanValue.lo = N3.frac (200324698487) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G034082P08AtanValue.hi = N3.frac (801298793949) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1602597587896 : Int) * 137438953472 = (200324698487 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P08AtanPositive.lo) = q11EdgeS001G034082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1602597587898 : Int) * 549755813888 = (801298793949 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P08AtanPositive.hi) = q11EdgeS001G034082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P08 : EV := ⟨⟨((-870655360449 : Rat) / 1099511627776), ((-870655358379 : Rat) / 1099511627776)⟩, ⟨((79440056237 : Rat) / 549755813888), ((317760228551 : Rat) / 2199023255552)⟩, ⟨((200324698487 : Rat) / 137438953472), ((801298793949 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G034082P08AtU_exact : edge q11EdgeS001G034082P08U q11EdgeS001G034082Y = q11EdgeS001G034082P08 := by
  refine q11Edge082_exact q11EdgeS001G034082P08U q11EdgeS001G034082Y q11EdgeS001G034082P08LogArgument q11EdgeS001G034082P08AtanArgument q11EdgeS001G034082P08LogValue q11EdgeS001G034082P08AtanValue q11EdgeS001G034082P08
    q11EdgeS001G034082P08LogArgument_exact q11EdgeS001G034082P08AtanArgument_exact q11EdgeS001G034082P08LogValue_exact q11EdgeS001G034082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P08U = N3.frac (230363656052046699679) (200654437900266605000) := rfl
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
  have hInt17 : 0 < (200654437900266605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200654437900266604999 rfl
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (230363656052046699679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230363656052046699679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P08LogValue.lo = N3.frac (79440056237) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G034082P08LogValue.hi = N3.frac (317760228551) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79440056237 : Int) * (549755813888 : Int) = (79440056237 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) = N3.frac (79440056237) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317760228551 : Int) * (2199023255552 : Int) = (317760228551 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) = N3.frac (317760228551) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P08AtanValue.lo = N3.frac (200324698487) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G034082P08AtanValue.hi = N3.frac (801298793949) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79440056237 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470315757651 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470315757651) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230363656052046699679 : Int) * (-470315757651 : Int) * (110310943818100221203961610240000 : Int) = (-108343657431372715048762943494029 : Int) * 200654437900266605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) - (1 : Rat))) = N3.frac (-108343657431372715048762943494029) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (43090212428945398907797504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (200324698487 : Int) * (43090212428945398907797504 : Int) = (8200479083434230039890625 : Int) * 40130887580053321 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.lo) = N3.frac (8200479083434230039890625) (43090212428945398907797504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (43090212428945398907797504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110310943818100221203961610240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-108343657431372715048762943494029 : Int) * 43090212428945398907797504 + (8200479083434230039890625 : Int) * 110310943818100221203961610240000) * (110310943818100221203961610240000 : Int) = (-87350430977781086146642943494029 : Int) * 110310943818100221203961610240000 * 43090212428945398907797504 := rfl
  have hBridge57 : ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.lo)) = N3.frac (-87350430977781086146642943494029) (110310943818100221203961610240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317760228551 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881263027001 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881263027001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230363656052046699679 : Int) * (-1881263027001 : Int) * (441243775272400884815846440960000 : Int) = (-433374628895490607439527515032679 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) - (1 : Rat))) = N3.frac (-433374628895490607439527515032679) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (801298793949 : Int) * (172360849715781595631190016 : Int) = (32801916333777856095796875 : Int) * 40130887580053321 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.hi) = N3.frac (32801916333777856095796875) (172360849715781595631190016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172360849715781595631190016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-433374628895490607439527515032679 : Int) * 172360849715781595631190016 + (32801916333777856095796875 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (-349401723081019295834287515032679 : Int) * 441243775272400884815846440960000 * 172360849715781595631190016 := rfl
  have hBridge77 : ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.hi)) = N3.frac (-349401723081019295834287515032679) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110310943818100221203961610240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-870655360449 : Int) * 110310943818100221203961610240000 ≤ (-87350430977781086146642943494029 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102219065061162271281834671210496 rfl
  have hInt80 : (-87350430977781086146642943494029 : Int) * 1099511627776 < ((-870655360449 : Int)+1) * 110310943818100221203961610240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8091878756937949922126939029503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.lo))) = N3.frac (-870655360449) 1099511627776 := root129_rdn_cert (-870655360449 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-870655358379 : Int)-1) * 441243775272400884815846440960000 < (-349401723081019295834287515032679 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 185658600347121750301354120708095 rfl
  have hInt84 : (-349401723081019295834287515032679 : Int) * 1099511627776 ≤ (-870655358379 : Int) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 255585174925279134514492320251904 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.hi))) = N3.frac (-870655358379) 1099511627776 := root129_rup_cert (-870655358379 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P08.g.lo = N3.frac (-870655360449) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-870655360449 : Int) * 1099511627776 = (-870655360449 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.lo))) = q11EdgeS001G034082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P08.g.hi = N3.frac (-870655358379) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-870655358379 : Int) * 1099511627776 = (-870655358379 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P08AtanValue.hi))) = q11EdgeS001G034082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P08.l.lo = N3.frac (79440056237) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79440056237 : Int) * 549755813888 = (79440056237 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.lo) = q11EdgeS001G034082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P08.l.hi = N3.frac (317760228551) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317760228551 : Int) * 2199023255552 = (317760228551 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P08LogValue.hi) = q11EdgeS001G034082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P08.a.lo = N3.frac (200324698487) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (200324698487 : Int) * 137438953472 = (200324698487 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G034082P08AtanValue.lo = q11EdgeS001G034082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P08.a.hi = N3.frac (801298793949) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (801298793949 : Int) * 549755813888 = (801298793949 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G034082P08AtanValue.hi = q11EdgeS001G034082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P08_exact : edge (q11EdgeS001G034082X - pinnedEdge 8) q11EdgeS001G034082Y = q11EdgeS001G034082P08 := by
  rw [q11EdgeS001G034082P08U_exact]
  exact q11EdgeS001G034082P08AtU_exact

end Li2Lean.P0.Q11Data
end
