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
def q11EdgeS001G034082P06U : Rat := ((280527265527113350929 : Rat) / 200654437900266605000)
def q11EdgeS001G034082P06LogArgument : Rat := ((79381934262677179296143643097599105163041 : Rat) / 40262203449071947362832730078226025000000)
def q11EdgeS001G034082P06AtanArgument : Rat := ((93509088509037783643 : Rat) / 8732999730000000000)
theorem q11EdgeS001G034082P06U_exact : q11EdgeS001G034082X - pinnedEdge 6 = q11EdgeS001G034082P06U := by
  have hBridge1 : q11EdgeS001G034082X = N3.frac (481181703427379955929) (200654437900266605000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481181703427379955929 : Int) * 32 - (32 : Int) * 200654437900266605000) * (200654437900266605000 : Int) = (280527265527113350929 : Int) * 200654437900266605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G034082X - pinnedEdge 6) = N3.frac (280527265527113350929) (200654437900266605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G034082P06U = N3.frac (280527265527113350929) (200654437900266605000) := rfl
  have hInt9 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (280527265527113350929 : Int) * 200654437900266605000 = (280527265527113350929 : Int) * 200654437900266605000 := rfl
  have hBridge12 : (q11EdgeS001G034082X - pinnedEdge 6) = q11EdgeS001G034082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G034082P06LogArgument_exact : q11EdgeS001G034082P06U ^ 2 + q11EdgeS001G034082Y ^ 2 = q11EdgeS001G034082P06LogArgument := by
  have hBridge1 : q11EdgeS001G034082P06U = N3.frac (280527265527113350929) (200654437900266605000) := rfl
  have hInt2 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (280527265527113350929 : Int) * (280527265527113350929 : Int) * (40262203449071947362832730078226025000000 : Int) = (78695546704119558640043643097599105163041 : Int) * 200654437900266605000 * 200654437900266605000 := rfl
  have hBridge6 : (q11EdgeS001G034082P06U * q11EdgeS001G034082P06U) = N3.frac (78695546704119558640043643097599105163041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06U ^ 2) = (q11EdgeS001G034082P06U * q11EdgeS001G034082P06U) := pow_two q11EdgeS001G034082P06U
  have hBridge8 : (q11EdgeS001G034082P06U ^ 2) = N3.frac (78695546704119558640043643097599105163041) (40262203449071947362832730078226025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((78695546704119558640043643097599105163041 : Int) * 1610488137962877894513309203129041 + (27455502342304826244000000000000 : Int) * 40262203449071947362832730078226025000000) * (40262203449071947362832730078226025000000 : Int) = (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 * 1610488137962877894513309203129041 := rfl
  have hBridge21 : ((q11EdgeS001G034082P06U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G034082P06LogArgument = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := rfl
  have hInt23 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 = (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 := rfl
  have hBridge26 : ((q11EdgeS001G034082P06U ^ 2) + (q11EdgeS001G034082Y ^ 2)) = q11EdgeS001G034082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G034082P06AtanArgument_exact : q11EdgeS001G034082P06U / q11EdgeS001G034082Y = q11EdgeS001G034082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G034082P06U = N3.frac (280527265527113350929) (200654437900266605000) := rfl
  have hBridge2 : q11EdgeS001G034082Y = N3.frac (5239799838000000) (40130887580053321) := rfl
  have hInt3 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5239799838000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (280527265527113350929 : Int) * 40130887580053321 * (8732999730000000000 : Int) = (93509088509037783643 : Int) * 200654437900266605000 * (5239799838000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G034082P06U / q11EdgeS001G034082Y) = N3.frac (93509088509037783643) (8732999730000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G034082P06AtanArgument = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hInt10 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (93509088509037783643 : Int) * 8732999730000000000 = (93509088509037783643 : Int) * 8732999730000000000 := rfl
  have hBridge13 : (q11EdgeS001G034082P06U / q11EdgeS001G034082Y) = q11EdgeS001G034082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G034082P06LogK : Int := 1
def q11EdgeS001G034082P06LogDown : Rat := ((1083911861251 : Rat) / 1099511627776)
def q11EdgeS001G034082P06LogUp : Rat := ((270977965313 : Rat) / 274877906944)
def q11EdgeS001G034082P06LogY : Rat := ((-15599766525 : Rat) / 2183423489027)
theorem q11EdgeS001G034082P06LogK_exact : logRed q11EdgeS001G034082P06LogArgument = q11EdgeS001G034082P06LogK := by
  have hBridge1 : q11EdgeS001G034082P06LogArgument = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := rfl
  have hInt2 : (40262203449071947362832730078226025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-17852250091294456880943370779855651425439 : Int) * 79381934262677179296143643097599105163041 + (35197928125830748063030925262798855157606 : Int) * 40262203449071947362832730078226025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G034082P06LogArgument.num = (79381934262677179296143643097599105163041 : Int) ∧ q11EdgeS001G034082P06LogArgument.den = (40262203449071947362832730078226025000000 : Nat) := N3.canonical hInt2 (-17852250091294456880943370779855651425439) (35197928125830748063030925262798855157606) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 79381934262677179296143643097599105163041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (79381934262677179296143643097599105163041 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 79381934262677179296143643097599105163041 = 135 := N3.log2 hInt5 hInt6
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
  have hInt21 : (79381934262677179296143643097599105163041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G034082P06LogArgument / pow2z (1 : Int)) = N3.frac (79381934262677179296143643097599105163041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (79381934262677179296143643097599105163041 : Int) * 3 ≤ (4 : Int) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83951824804544041014230911333010884510877 rfl
  have hBridge42 : (q11EdgeS001G034082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80524406898143894725665460156452050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80524406898143894725665460156452049999999 rfl
  have hInt45 : (2 : Int) * 80524406898143894725665460156452050000000 ≤ (79381934262677179296143643097599105163041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77096988991743748437100008979893215489123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G034082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G034082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G034082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 79381934262677179296143643097599105163041 : Int) - (Nat.log2 40262203449071947362832730078226025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G034082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G034082P06LogDown_exact : rdn (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK) = q11EdgeS001G034082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogArgument = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80524406898143894725665460156452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79381934262677179296143643097599105163041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK) = N3.frac (79381934262677179296143643097599105163041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80524406898143894725665460156452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083911861251 : Int) * 80524406898143894725665460156452050000000 ≤ (79381934262677179296143643097599105163041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63599262192852024012655783261701234226816 rfl
  have hInt18 : (79381934262677179296143643097599105163041 : Int) * 1099511627776 < ((1083911861251 : Int)+1) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16925144705291870713009676894750815773183 rfl
  have hBridge19 : (rdn (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK)) = N3.frac (1083911861251) 1099511627776 := root129_rdn_cert (1083911861251 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P06LogDown = N3.frac (1083911861251) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083911861251 : Int) * 1099511627776 = (1083911861251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK)) = q11EdgeS001G034082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P06LogUp_exact : rup (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK) = q11EdgeS001G034082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G034082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G034082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G034082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogArgument = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := rfl
  have hInt10 : (40262203449071947362832730078226025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80524406898143894725665460156452050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79381934262677179296143643097599105163041 : Int) * 1 * (80524406898143894725665460156452050000000 : Int) = (79381934262677179296143643097599105163041 : Int) * 40262203449071947362832730078226025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK) = N3.frac (79381934262677179296143643097599105163041) (80524406898143894725665460156452050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80524406898143894725665460156452050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083911861252 : Int)-1) * 80524406898143894725665460156452050000000 < (79381934262677179296143643097599105163041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63599262192852024012655783261701234226815 rfl
  have hInt18 : (79381934262677179296143643097599105163041 : Int) * 1099511627776 ≤ (1083911861252 : Int) * 80524406898143894725665460156452050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16925144705291870713009676894750815773184 rfl
  have hBridge19 : (rup (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK)) = N3.frac (1083911861252) 1099511627776 := root129_rup_cert (1083911861252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G034082P06LogUp = N3.frac (270977965313) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083911861252 : Int) * 274877906944 = (270977965313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G034082P06LogArgument / pow2z q11EdgeS001G034082P06LogK)) = q11EdgeS001G034082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G034082P06LogY_exact : logCoordinate q11EdgeS001G034082P06LogDown = q11EdgeS001G034082P06LogY := by
  have hBridge1 : q11EdgeS001G034082P06LogDown = N3.frac (1083911861251) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083911861251 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15599766525 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G034082P06LogDown - (1 : Rat)) = N3.frac (-15599766525) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083911861251 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183423489027 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G034082P06LogDown + (1 : Rat)) = N3.frac (2183423489027) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15599766525 : Int) * 1099511627776 * (2183423489027 : Int) = (-15599766525 : Int) * 1099511627776 * (2183423489027 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G034082P06LogDown - (1 : Rat)) / (q11EdgeS001G034082P06LogDown + (1 : Rat))) = N3.frac (-15599766525) (2183423489027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G034082P06LogDown = ((q11EdgeS001G034082P06LogDown - (1 : Rat)) / (q11EdgeS001G034082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G034082P06LogDown = N3.frac (-15599766525) (2183423489027) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt23 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15599766525 : Int) * 2183423489027 = (-15599766525 : Int) * 2183423489027 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G034082P06LogDown = q11EdgeS001G034082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G034082P06LogH0 : Rat := ((27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764 : Rat) / 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139)
def q11EdgeS001G034082P06LogH1 : Rat := ((5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291 : Rat) / 17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873)
def q11EdgeS001G034082P06LogH2 : Rat := ((1191890584338573673048681637115551198648057406102981365366417214435220121504 : Rat) / 5959235631559719395737721075250342284418127026724981806768134762685385716895)
def q11EdgeS001G034082P06LogH3 : Rat := ((250012567655453703797160041583937964197883088181351 : Rat) / 1750018490910481243796259801671304177275647066916957)
def q11EdgeS001G034082P06LogH4 : Rat := ((52442909631223928478654644 : Rat) / 471966475111048960951266171)
def q11EdgeS001G034082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P06LogP1 : Rat := ((243352715634510575625 : Rat) / 4767338132434837989406729)
def q11EdgeS001G034082P06LogP2 : Rat := ((59220544206690967951716814329968844140625 : Rat) / 22727512868967288880470906515211742562021390479441)
def q11EdgeS001G034082P06LogP3 : Rat := ((14411480254051829810441520729881087154532715530858877197265625 : Rat) / 108349738755631261740685837731824405171238673213181487395784268412461558489)
def q11EdgeS001G034082P06LogP4 : Rat := ((3507072856136639166695627189953128139924379628980520707185824041000073394775390625 : Rat) / 516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481)
def q11EdgeS001G034082P06LogP5 : Rat := ((853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625 : Rat) / 2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649)
def q11EdgeS001G034082P06LogP6 : Rat := ((207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625 : Rat) / 11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121)
theorem q11EdgeS001G034082P06LogH6_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 6 0 = q11EdgeS001G034082P06LogH6 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G034082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G034082P06LogH5_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 5 1 = q11EdgeS001G034082P06LogH5 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4767338132434837989406729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH6)) = q11EdgeS001G034082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 5 0 q11EdgeS001G034082P06LogH6 q11EdgeS001G034082P06LogH5 q11EdgeS001G034082P06LogH6_exact hBridge32
theorem q11EdgeS001G034082P06LogH4_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 4 2 = q11EdgeS001G034082P06LogH4 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH4 = N3.frac (52442909631223928478654644) (471966475111048960951266171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52440719456783217883474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (1 : Int) * (52440719456783217883474019 : Int) = (243352715634510575625 : Int) * 4767338132434837989406729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH5) = N3.frac (243352715634510575625) (52440719456783217883474019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52440719456783217883474019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471966475111048960951266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52440719456783217883474019 + (243352715634510575625 : Int) * 9) * (471966475111048960951266171 : Int) = (52442909631223928478654644 : Int) * 9 * 52440719456783217883474019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH5)) = N3.frac (52442909631223928478654644) (471966475111048960951266171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471966475111048960951266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471966475111048960951266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52442909631223928478654644 : Int) * 471966475111048960951266171 = (52442909631223928478654644 : Int) * 471966475111048960951266171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH5)) = q11EdgeS001G034082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 4 1 q11EdgeS001G034082P06LogH5 q11EdgeS001G034082P06LogH4 q11EdgeS001G034082P06LogH5_exact hBridge32
theorem q11EdgeS001G034082P06LogH3_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 3 3 = q11EdgeS001G034082P06LogH3 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH3 = N3.frac (250012567655453703797160041583937964197883088181351) (1750018490910481243796259801671304177275647066916957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH4 = N3.frac (52442909631223928478654644) (471966475111048960951266171) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471966475111048960951266171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250002641558640177685179971667329168182235295273851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (52442909631223928478654644 : Int) * (250002641558640177685179971667329168182235295273851 : Int) = (1418013830503730282867130944113716521113272500 : Int) * 4767338132434837989406729 * 471966475111048960951266171 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH4) = N3.frac (1418013830503730282867130944113716521113272500) (250002641558640177685179971667329168182235295273851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250002641558640177685179971667329168182235295273851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1750018490910481243796259801671304177275647066916957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250002641558640177685179971667329168182235295273851 + (1418013830503730282867130944113716521113272500 : Int) * 7) * (1750018490910481243796259801671304177275647066916957 : Int) = (250012567655453703797160041583937964197883088181351 : Int) * 7 * 250002641558640177685179971667329168182235295273851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH4)) = N3.frac (250012567655453703797160041583937964197883088181351) (1750018490910481243796259801671304177275647066916957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1750018490910481243796259801671304177275647066916957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1750018490910481243796259801671304177275647066916957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250012567655453703797160041583937964197883088181351 : Int) * 1750018490910481243796259801671304177275647066916957 = (250012567655453703797160041583937964197883088181351 : Int) * 1750018490910481243796259801671304177275647066916957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH4)) = q11EdgeS001G034082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 3 2 q11EdgeS001G034082P06LogH4 q11EdgeS001G034082P06LogH3 q11EdgeS001G034082P06LogH4_exact hBridge32
theorem q11EdgeS001G034082P06LogH2_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 2 4 = q11EdgeS001G034082P06LogH2 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH2 = N3.frac (1191890584338573673048681637115551198648057406102981365366417214435220121504) (5959235631559719395737721075250342284418127026724981806768134762685385716895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH3 = N3.frac (250012567655453703797160041583937964197883088181351) (1750018490910481243796259801671304177275647066916957) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1750018490910481243796259801671304177275647066916957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1191847126311943879147544215050068456883625405344996361353626952537077143379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (250012567655453703797160041583937964197883088181351 : Int) * (1191847126311943879147544215050068456883625405344996361353626952537077143379 : Int) = (8691605325958780227484413096548352886400151597000802558052379628595625 : Int) * 4767338132434837989406729 * 1750018490910481243796259801671304177275647066916957 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH3) = N3.frac (8691605325958780227484413096548352886400151597000802558052379628595625) (1191847126311943879147544215050068456883625405344996361353626952537077143379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1191847126311943879147544215050068456883625405344996361353626952537077143379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5959235631559719395737721075250342284418127026724981806768134762685385716895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1191847126311943879147544215050068456883625405344996361353626952537077143379 + (8691605325958780227484413096548352886400151597000802558052379628595625 : Int) * 5) * (5959235631559719395737721075250342284418127026724981806768134762685385716895 : Int) = (1191890584338573673048681637115551198648057406102981365366417214435220121504 : Int) * 5 * 1191847126311943879147544215050068456883625405344996361353626952537077143379 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH3)) = N3.frac (1191890584338573673048681637115551198648057406102981365366417214435220121504) (5959235631559719395737721075250342284418127026724981806768134762685385716895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5959235631559719395737721075250342284418127026724981806768134762685385716895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5959235631559719395737721075250342284418127026724981806768134762685385716895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1191890584338573673048681637115551198648057406102981365366417214435220121504 : Int) * 5959235631559719395737721075250342284418127026724981806768134762685385716895 = (1191890584338573673048681637115551198648057406102981365366417214435220121504 : Int) * 5959235631559719395737721075250342284418127026724981806768134762685385716895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH3)) = q11EdgeS001G034082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 2 3 q11EdgeS001G034082P06LogH3 q11EdgeS001G034082P06LogH2 q11EdgeS001G034082P06LogH3_exact hBridge32
theorem q11EdgeS001G034082P06LogH1_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 1 5 = q11EdgeS001G034082P06LogH1 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH1 = N3.frac (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291) (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH2 = N3.frac (1191890584338573673048681637115551198648057406102981365366417214435220121504) (5959235631559719395737721075250342284418127026724981806768134762685385716895) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5959235631559719395737721075250342284418127026724981806768134762685385716895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (1191890584338573673048681637115551198648057406102981365366417214435220121504 : Int) * (5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291 : Int) = (58009962087599112662920998948060737425212970988871142278154338624568366793165772385817096148000 : Int) * 4767338132434837989406729 * 5959235631559719395737721075250342284418127026724981806768134762685385716895 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH2) = N3.frac (58009962087599112662920998948060737425212970988871142278154338624568366793165772385817096148000) (5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291 + (58009962087599112662920998948060737425212970988871142278154338624568366793165772385817096148000 : Int) * 3) * (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 : Int) = (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291 : Int) * 3 * 5681938253299810990189760643491307426494462094451865940571745053806855496410758437771241874280397291 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH2)) = N3.frac (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291) (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291 : Int) * 17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 = (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291 : Int) * 17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH2)) = q11EdgeS001G034082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 1 4 q11EdgeS001G034082P06LogH2 q11EdgeS001G034082P06LogH1 q11EdgeS001G034082P06LogH2_exact hBridge32
theorem q11EdgeS001G034082P06LogH0_exact : hsum (q11EdgeS001G034082P06LogY ^ 2) 0 6 = q11EdgeS001G034082P06LogH0 := by
  have hBridge1 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt2 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge6 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge8 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G034082P06LogH0 = N3.frac (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764) (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G034082P06LogH1 = N3.frac (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291) (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873) := rfl
  have hInt19 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (243352715634510575625 : Int) * (5682112283186073787527749406488151608706737733364832553998579516822729201511137935088399325568841291 : Int) * (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) = (460919151551180080651829881272162176960650484396686669516388701177192303183013931992528163974353529631834111038892710625 : Int) * 4767338132434837989406729 * 17045814759899432970569281930473922279483386283355597821715235161420566489232275313313725622841191873 := rfl
  have hBridge23 : ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH1) = N3.frac (460919151551180080651829881272162176960650484396686669516388701177192303183013931992528163974353529631834111038892710625) (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 + (460919151551180080651829881272162176960650484396686669516388701177192303183013931992528163974353529631834111038892710625 : Int) * 1) * (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) = (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764 : Int) * 1 * 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH1)) = N3.frac (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764) (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764 : Int) * 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 = (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764 : Int) * 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G034082P06LogY ^ 2) * q11EdgeS001G034082P06LogH1)) = q11EdgeS001G034082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 0 5 q11EdgeS001G034082P06LogH1 q11EdgeS001G034082P06LogH0 q11EdgeS001G034082P06LogH1_exact hBridge32
theorem q11EdgeS001G034082P06LogP0_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P06LogP0 := by
  have hBridge1 : q11EdgeS001G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G034082P06LogP1_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P06LogP1 := by
  have hBridge1 : q11EdgeS001G034082P06LogP1 = N3.frac (243352715634510575625) (4767338132434837989406729) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (243352715634510575625 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 1 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP0 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243352715634510575625 : Int) * 4767338132434837989406729 = (243352715634510575625 : Int) * 4767338132434837989406729 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP0 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 0 q11EdgeS001G034082P06LogP0 q11EdgeS001G034082P06LogP1 q11EdgeS001G034082P06LogP0_exact hBridge19
theorem q11EdgeS001G034082P06LogP2_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P06LogP2 := by
  have hBridge1 : q11EdgeS001G034082P06LogP2 = N3.frac (59220544206690967951716814329968844140625) (22727512868967288880470906515211742562021390479441) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP1 = N3.frac (243352715634510575625) (4767338132434837989406729) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22727512868967288880470906515211742562021390479441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243352715634510575625 : Int) * (243352715634510575625 : Int) * (22727512868967288880470906515211742562021390479441 : Int) = (59220544206690967951716814329968844140625 : Int) * 4767338132434837989406729 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP1 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (59220544206690967951716814329968844140625) (22727512868967288880470906515211742562021390479441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22727512868967288880470906515211742562021390479441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22727512868967288880470906515211742562021390479441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59220544206690967951716814329968844140625 : Int) * 22727512868967288880470906515211742562021390479441 = (59220544206690967951716814329968844140625 : Int) * 22727512868967288880470906515211742562021390479441 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP1 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 1 q11EdgeS001G034082P06LogP1 q11EdgeS001G034082P06LogP2 q11EdgeS001G034082P06LogP1_exact hBridge19
theorem q11EdgeS001G034082P06LogP3_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P06LogP3 := by
  have hBridge1 : q11EdgeS001G034082P06LogP3 = N3.frac (14411480254051829810441520729881087154532715530858877197265625) (108349738755631261740685837731824405171238673213181487395784268412461558489) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP2 = N3.frac (59220544206690967951716814329968844140625) (22727512868967288880470906515211742562021390479441) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (22727512868967288880470906515211742562021390479441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108349738755631261740685837731824405171238673213181487395784268412461558489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59220544206690967951716814329968844140625 : Int) * (243352715634510575625 : Int) * (108349738755631261740685837731824405171238673213181487395784268412461558489 : Int) = (14411480254051829810441520729881087154532715530858877197265625 : Int) * 22727512868967288880470906515211742562021390479441 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP2 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (14411480254051829810441520729881087154532715530858877197265625) (108349738755631261740685837731824405171238673213181487395784268412461558489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108349738755631261740685837731824405171238673213181487395784268412461558489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108349738755631261740685837731824405171238673213181487395784268412461558489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14411480254051829810441520729881087154532715530858877197265625 : Int) * 108349738755631261740685837731824405171238673213181487395784268412461558489 = (14411480254051829810441520729881087154532715530858877197265625 : Int) * 108349738755631261740685837731824405171238673213181487395784268412461558489 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP2 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 2 q11EdgeS001G034082P06LogP2 q11EdgeS001G034082P06LogP3 q11EdgeS001G034082P06LogP2_exact hBridge19
theorem q11EdgeS001G034082P06LogP4_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P06LogP4 := by
  have hBridge1 : q11EdgeS001G034082P06LogP4 = N3.frac (3507072856136639166695627189953128139924379628980520707185824041000073394775390625) (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP3 = N3.frac (14411480254051829810441520729881087154532715530858877197265625) (108349738755631261740685837731824405171238673213181487395784268412461558489) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (108349738755631261740685837731824405171238673213181487395784268412461558489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14411480254051829810441520729881087154532715530858877197265625 : Int) * (243352715634510575625 : Int) * (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 : Int) = (3507072856136639166695627189953128139924379628980520707185824041000073394775390625 : Int) * 108349738755631261740685837731824405171238673213181487395784268412461558489 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP3 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (3507072856136639166695627189953128139924379628980520707185824041000073394775390625) (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3507072856136639166695627189953128139924379628980520707185824041000073394775390625 : Int) * 516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 = (3507072856136639166695627189953128139924379628980520707185824041000073394775390625 : Int) * 516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP3 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 3 q11EdgeS001G034082P06LogP3 q11EdgeS001G034082P06LogP4 q11EdgeS001G034082P06LogP3_exact hBridge19
theorem q11EdgeS001G034082P06LogP5_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P06LogP5 := by
  have hBridge1 : q11EdgeS001G034082P06LogP5 = N3.frac (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625) (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP4 = N3.frac (3507072856136639166695627189953128139924379628980520707185824041000073394775390625) (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3507072856136639166695627189953128139924379628980520707185824041000073394775390625 : Int) * (243352715634510575625 : Int) * (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 : Int) = (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625 : Int) * 516539841209073726380887331226482493317678372222896903688340459436986863310068948888294715843672481 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP4 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625) (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625 : Int) * 2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 = (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625 : Int) * 2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP4 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 4 q11EdgeS001G034082P06LogP4 q11EdgeS001G034082P06LogP5 q11EdgeS001G034082P06LogP4_exact hBridge19
theorem q11EdgeS001G034082P06LogP6_exact : (q11EdgeS001G034082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P06LogP6 := by
  have hBridge1 : q11EdgeS001G034082P06LogP6 = N3.frac (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625) (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121) := rfl
  have hBridge2 : q11EdgeS001G034082P06LogP5 = N3.frac (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625) (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649) := rfl
  have hBridge3 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hInt4 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge8 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge10 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge9.trans hBridge8
  have hInt11 : (2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853455703468930368896790186615877193061058230235906058562844415718348461912778294165477848052978515625 : Int) * (243352715634510575625 : Int) * (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 : Int) = (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625 : Int) * 2462520081917853306174763210959050961427075767890287212008960872082358007510333906171840902408815262979521693493061773524649 * 4767338132434837989406729 := rfl
  have hBridge15 : (q11EdgeS001G034082P06LogP5 * (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625) (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625 : Int) * 11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 = (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625 : Int) * 11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 := rfl
  have hBridge19 : (q11EdgeS001G034082P06LogP5 * (q11EdgeS001G034082P06LogY ^ 2)) = q11EdgeS001G034082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06LogY ^ 2) 5 q11EdgeS001G034082P06LogP5 q11EdgeS001G034082P06LogP6 q11EdgeS001G034082P06LogP5_exact hBridge19
def q11EdgeS001G034082P06LogPositive : QI := ⟨((746411896265 : Rat) / 1099511627776), ((746411896267 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P06LogPositive_exact : logPos q11EdgeS001G034082P06LogArgument q11EdgeS001G034082P06LogK = q11EdgeS001G034082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G034082P06LogArgument q11EdgeS001G034082P06LogK q11EdgeS001G034082P06LogDown q11EdgeS001G034082P06LogUp q11EdgeS001G034082P06LogY q11EdgeS001G034082P06LogH0 q11EdgeS001G034082P06LogP6 q11EdgeS001G034082P06LogPositive
    q11EdgeS001G034082P06LogDown_exact q11EdgeS001G034082P06LogUp_exact q11EdgeS001G034082P06LogY_exact q11EdgeS001G034082P06LogH0_exact q11EdgeS001G034082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06LogDown = N3.frac (1083911861251) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P06LogUp = N3.frac (270977965313) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G034082P06LogY = N3.frac (-15599766525) (2183423489027) := rfl
  have hBridge7 : q11EdgeS001G034082P06LogH0 = N3.frac (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764) (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139) := rfl
  have hBridge8 : q11EdgeS001G034082P06LogP6 = N3.frac (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625) (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083911861251 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083911861250 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G034082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183423489027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183423489026 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15599766525 : Int) * 1 < (0 : Int) * 2183423489027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15599766524 rfl
  have hBridge16 : q11EdgeS001G034082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G034082P06LogY) = N3.frac (15599766525) (2183423489027) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15599766525) (2183423489027))
  have hInt18 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15599766525 : Int) * (27088181820247937548003047150430832737874794097277556018768085981607115274916855981822242454660942246304370462534718401481764 : Int) * (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) = (-422569311982617343361628515535287543872173312599978012015390659434196442567464142103476626344653597078857223302647866769736732445150100 : Int) * 2183423489027 * 27087720901096386367922395320549560575697833446793159332098569592905938082613672967890249926496967892774738628423679508771139 := rfl
  have hBridge22 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0) = N3.frac (-422569311982617343361628515535287543872173312599978012015390659434196442567464142103476626344653597078857223302647866769736732445150100) (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-422569311982617343361628515535287543872173312599978012015390659434196442567464142103476626344653597078857223302647866769736732445150100 : Int) * (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) = (-845138623965234686723257031070575087744346625199956024030781318868392885134928284206953252689307194157714446605295733539473464890300200 : Int) * 1 * 59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) = N3.frac (-845138623965234686723257031070575087744346625199956024030781318868392885134928284206953252689307194157714446605295733539473464890300200) (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25632662254091153796934470419795210677990167001803896683406962182894760862654094634736864675635877811784477816139970295068641745043419875067529552852795884173267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15599766525 : Int) * (207690763112925793095495764370076314562479089634484143274845719449784143977314771520848037569992713985295355319976806640625 : Int) * (25632662254091153796934470419795210677990167001803896683406962182894760862654094634736864675635877811784477816139970295068641745043419875067529552852795884173267 : Int) = (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 2183423489027 * 11739665888413543039404072636928245813514331192962177453792603855074841396728728659850553161205784241900642867733046054832402465540639335174767963121 := rfl
  have hBridge32 : ((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) = N3.frac (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125) (25632662254091153796934470419795210677990167001803896683406962182894760862654094634736864675635877811784477816139970295068641745043419875067529552852795884173267) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183423489027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15599766525 : Int) * (-15599766525 : Int) * (4767338132434837989406729 : Int) = (243352715634510575625 : Int) * 2183423489027 * 2183423489027 := rfl
  have hBridge37 : (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) = N3.frac (243352715634510575625) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G034082P06LogY ^ 2) = (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogY) := pow_two q11EdgeS001G034082P06LogY
  have hBridge39 : (q11EdgeS001G034082P06LogY ^ 2) = N3.frac (243352715634510575625) (4767338132434837989406729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4767338132434837989406729 - (243352715634510575625 : Int) * 1) * (4767338132434837989406729 : Int) = (4767094779719203478831104 : Int) * 1 * 4767338132434837989406729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2)) = N3.frac (4767094779719203478831104) (4767338132434837989406729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25632662254091153796934470419795210677990167001803896683406962182894760862654094634736864675635877811784477816139970295068641745043419875067529552852795884173267 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4767338132434837989406729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25631353813658528251881432888076232420397409037242507582942829530318181528495446761956888653469475205595757267199580701695839190760748290892440419559155949371392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4767094779719203478831104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 4767338132434837989406729 * (25631353813658528251881432888076232420397409037242507582942829530318181528495446761956888653469475205595757267199580701695839190760748290892440419559155949371392 : Int) = (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 25632662254091153796934470419795210677990167001803896683406962182894760862654094634736864675635877811784477816139970295068641745043419875067529552852795884173267 * (4767094779719203478831104 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))) = N3.frac (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125) (25631353813658528251881432888076232420397409037242507582942829530318181528495446761956888653469475205595757267199580701695839190760748290892440419559155949371392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25631353813658528251881432888076232420397409037242507582942829530318181528495446761956888653469475205595757267199580701695839190760748290892440419559155949371392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * (12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 : Int) = (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 1 * 25631353813658528251881432888076232420397409037242507582942829530318181528495446761956888653469475205595757267199580701695839190760748290892440419559155949371392 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2)))) = N3.frac (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125) (12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G034082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G034082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G034082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G034082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((270977965313 : Int) * 1099511627776 - (1083911861251 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083911861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083911861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083911861251 : Int) = (1 : Int) * 1099511627776 * (1083911861251 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) / q11EdgeS001G034082P06LogDown) = N3.frac (1) (1083911861251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-845138623965234686723257031070575087744346625199956024030781318868392885134928284206953252689307194157714446605295733539473464890300200 : Int) * 12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 - (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753) * (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) = (-2014427961221870595519234155339795838878919982278974835592038457672656391333060962264006780975953545739787706026795638024274643888402169108133945531157209569775 : Int) * 59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 * 12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) = N3.frac (-2014427961221870595519234155339795838878919982278974835592038457672656391333060962264006780975953545739787706026795638024274643888402169108133945531157209569775) (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G034082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2014427961221870595519234155339795838878919982278974835592038457672656391333060962264006780975953545739787706026795638024274643888402169108133945531157209569775 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) * (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Int) = (45633423568283599929510314175588870354108431086868804642824719717831131396082916408310830102594782063494357415459263112781695262257233356174663890221601838344731845161315269701 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogK : Rat) * L2.lo)) = N3.frac (45633423568283599929510314175588870354108431086868804642824719717831131396082916408310830102594782063494357415459263112781695262257233356174663890221601838344731845161315269701) (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-845138623965234686723257031070575087744346625199956024030781318868392885134928284206953252689307194157714446605295733539473464890300200 : Int) * 12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 + (3239927413960724581940190953299604203607131323492500223902242128812284107693095332158948556096314684121709826158554852008819580078125 : Int) * 59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753) * (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) = (-2014427961221870595519234084061392731742979179594773863000745978315767274498056036414679947105703176491690398529927403905351593210785993619927201337126447851025 : Int) * 59143966079661464313070756503965499623261850249681857313286983814418654356166776398886483633727039932378615840240822826226325764620791753 * 12815676906829264125940716444038116210198704518621253791471414765159090764247723380978444326734737602797878633599790350847919595380374145446220209779577974685696 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) = N3.frac (-2014427961221870595519234084061392731742979179594773863000745978315767274498056036414679947105703176491690398529927403905351593210785993619927201337126447851025) (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083911861251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2014427961221870595519234084061392731742979179594773863000745978315767274498056036414679947105703176491690398529927403905351593210785993619927201337126447851025 : Int) * 1083911861251 + (1 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) * (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) = (-2014427961091811638684479872233624409429501488615338359555327476394432991364406396114103055941562582303762396430495874165277663071766545170243492193696554788369 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 * 1083911861251 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) / q11EdgeS001G034082P06LogDown)) = N3.frac (-2014427961091811638684479872233624409429501488615338359555327476394432991364406396114103055941562582303762396430495874165277663071766545170243492193696554788369) (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G034082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2014427961091811638684479872233624409429501488615338359555327476394432991364406396114103055941562582303762396430495874165277663071766545170243492193696554788369 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656) * (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Int) = (45633423568345616872953482209704324710700021193140575002984067600570702581993541927379859778765663297008565349452784744732919420442349798758328578754738573489020109582575797179 : Int) * 140972445975121905385347880884419278312185749704833791706185562416749998406724957190762887594082113630776664969597693859327115549184115599908422307575357721542656 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) / q11EdgeS001G034082P06LogDown)) + ((q11EdgeS001G034082P06LogK : Rat) * L2.hi)) = N3.frac (45633423568345616872953482209704324710700021193140575002984067600570702581993541927379859778765663297008565349452784744732919420442349798758328578754738573489020109582575797179) (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746411896265 : Int) * 67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 ≤ (45633423568283599929510314175588870354108431086868804642824719717831131396082916408310830102594782063494357415459263112781695262257233356174663890221601838344731845161315269701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3886813732761260633676913666788954116878727556599030463527327925948188799323342774698201534217847080641408442472419368325552617915532931166533174291898587541741494070962814976 rfl
  have hInt115 : (45633423568283599929510314175588870354108431086868804642824719717831131396082916408310830102594782063494357415459263112781695262257233356174663890221601838344731845161315269701 : Int) * 1099511627776 < ((746411896265 : Int)+1) * 67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63334086790959435522513901726858849338562628007915984044808530617805434403346257326182844567391437144239127145600211446859572518070850316165287460347535140458258505929037185023 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogK : Rat) * L2.lo))) = N3.frac (746411896265) 1099511627776 := root129_rdn_cert (746411896265 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746411896267 : Int)-1) * 67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 < (45633423568345616872953482209704324710700021193140575002984067600570702581993541927379859778765663297008565349452784744732919420442349798758328578754738573489020109582575797179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4854263643930379814059218206991143640488427328158385248836558291013146922607490029312939226186093184311806639758233755113121203196754440275925913331040702335810643183118843903 rfl
  have hInt119 : (45633423568345616872953482209704324710700021193140575002984067600570702581993541927379859778765663297008565349452784744732919420442349798758328578754738573489020109582575797179 : Int) * 1099511627776 ≤ (746411896267 : Int) * 67220900523720696156190815393647803455441355564515014508335858543753623202669600100881046101609284224880535588072630815185125135986383247331820634639433728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62366636879790316342131597186656659814952928236356629259499300252740476280062110071568106875423191040568728948314397060072003932789628807055894721308393025664189356816881156096 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) / q11EdgeS001G034082P06LogDown)) + ((q11EdgeS001G034082P06LogK : Rat) * L2.hi))) = N3.frac (746411896267) 1099511627776 := root129_rup_cert (746411896267 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G034082P06LogPositive.lo = N3.frac (746411896265) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G034082P06LogPositive.hi = N3.frac (746411896267) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746411896265 : Int) * 1099511627776 = (746411896265 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogK : Rat) * L2.lo))) = q11EdgeS001G034082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746411896267 : Int) * 1099511627776 = (746411896267 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G034082P06LogY * q11EdgeS001G034082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G034082P06LogY) * q11EdgeS001G034082P06LogP6) / ((1 : Rat) - (q11EdgeS001G034082P06LogY ^ 2))))) + ((q11EdgeS001G034082P06LogUp - q11EdgeS001G034082P06LogDown) / q11EdgeS001G034082P06LogDown)) + ((q11EdgeS001G034082P06LogK : Rat) * L2.hi))) = q11EdgeS001G034082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G034082P06LogValue : QI := ⟨((746411896265 : Rat) / 1099511627776), ((746411896267 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G034082P06LogValue_exact : logI q11EdgeS001G034082P06LogArgument = q11EdgeS001G034082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G034082P06LogArgument q11EdgeS001G034082P06LogK q11EdgeS001G034082P06LogPositive q11EdgeS001G034082P06LogValue q11EdgeS001G034082P06LogK_exact q11EdgeS001G034082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06LogArgument = N3.frac (79381934262677179296143643097599105163041) (40262203449071947362832730078226025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40262203449071947362832730078226025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40262203449071947362832730078226024999999 rfl
  have hInt7 : (0 : Int) * 40262203449071947362832730078226025000000 < (79381934262677179296143643097599105163041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79381934262677179296143643097599105163040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G034082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P06LogPositive.lo = N3.frac (746411896265) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G034082P06LogPositive.hi = N3.frac (746411896267) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G034082P06LogValue.lo = N3.frac (746411896265) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G034082P06LogValue.hi = N3.frac (746411896267) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746411896265 : Int) * 1099511627776 = (746411896265 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G034082P06LogPositive.lo = q11EdgeS001G034082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746411896267 : Int) * 1099511627776 = (746411896267 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G034082P06LogPositive.hi = q11EdgeS001G034082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G034082P06AtanMagnitude : Rat := ((93509088509037783643 : Rat) / 8732999730000000000)
def q11EdgeS001G034082P06AtanReduced : Rat := ((8732999730000000000 : Rat) / 93509088509037783643)
def q11EdgeS001G034082P06AtanRatio : Rat := ((8732999730000000000 : Rat) / 93509088509037783643)
def q11EdgeS001G034082P06AtanDown : Rat := ((102685577429 : Rat) / 1099511627776)
def q11EdgeS001G034082P06AtanUp : Rat := ((51342788715 : Rat) / 549755813888)
def q11EdgeS001G034082P06AtanIndex : Nat := 0
theorem q11EdgeS001G034082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G034082P06AtanArgument = q11EdgeS001G034082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G034082P06AtanArgument = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt5 : (0 : Int) * 8732999730000000000 ≤ (93509088509037783643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93509088509037783643 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G034082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G034082P06AtanMagnitude = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hInt8 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93509088509037783643 : Int) * 8732999730000000000 = (93509088509037783643 : Int) * 8732999730000000000 := rfl
  have hBridge11 : q11EdgeS001G034082P06AtanArgument = q11EdgeS001G034082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G034082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G034082P06AtanMagnitude = q11EdgeS001G034082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G034082P06AtanMagnitude = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt5 : (1 : Int) * 8732999730000000000 < (93509088509037783643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84776088779037783642 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8732999730000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8732999730000000000 * (93509088509037783643 : Int) = (8732999730000000000 : Int) * 1 * (93509088509037783643 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G034082P06AtanMagnitude) = N3.frac (8732999730000000000) (93509088509037783643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G034082P06AtanReduced = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hInt14 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8732999730000000000 : Int) * 93509088509037783643 = (8732999730000000000 : Int) * 93509088509037783643 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G034082P06AtanMagnitude) = q11EdgeS001G034082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G034082P06AtanIndex_exact : atIdx q11EdgeS001G034082P06AtanReduced = q11EdgeS001G034082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G034082P06AtanReduced = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (93509088509037783643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93509088509037783642 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8732999730000000000 : Int) * 8 < (1 : Int) * 93509088509037783643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23645090669037783642 rfl
  have hBridge13 : q11EdgeS001G034082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G034082P06AtanIndex]
theorem q11EdgeS001G034082P06AtanRatio_exact : (q11EdgeS001G034082P06AtanReduced - (q11EdgeS001G034082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G034082P06AtanReduced * ((q11EdgeS001G034082P06AtanIndex : Rat) / 4)) = q11EdgeS001G034082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G034082P06AtanReduced = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G034082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G034082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G034082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8732999730000000000 : Int) * 1 - (0 : Int) * 93509088509037783643) * (93509088509037783643 : Int) = (8732999730000000000 : Int) * 93509088509037783643 * 1 := rfl
  have hBridge16 : (q11EdgeS001G034082P06AtanReduced - ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (8732999730000000000) (93509088509037783643) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8732999730000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 93509088509037783643 * 1 := rfl
  have hBridge22 : (q11EdgeS001G034082P06AtanReduced * ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G034082P06AtanReduced * ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8732999730000000000 : Int) * 1 * (93509088509037783643 : Int) = (8732999730000000000 : Int) * 93509088509037783643 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P06AtanReduced - ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P06AtanReduced * ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8732999730000000000) (93509088509037783643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G034082P06AtanRatio = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hInt35 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (93509088509037783643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8732999730000000000 : Int) * 93509088509037783643 = (8732999730000000000 : Int) * 93509088509037783643 := rfl
  have hBridge38 : ((q11EdgeS001G034082P06AtanReduced - ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G034082P06AtanReduced * ((q11EdgeS001G034082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G034082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G034082P06AtanDown_exact : rdn q11EdgeS001G034082P06AtanRatio = q11EdgeS001G034082P06AtanDown := by
  have hBridge1 : q11EdgeS001G034082P06AtanRatio = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hInt2 : 0 < (93509088509037783643 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102685577429 : Int) * 93509088509037783643 ≤ (8732999730000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89655001920173806153 rfl
  have hInt4 : (8732999730000000000 : Int) * 1099511627776 < ((102685577429 : Int)+1) * 93509088509037783643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3854086588863977489 rfl
  have hBridge5 : (rdn q11EdgeS001G034082P06AtanRatio) = N3.frac (102685577429) 1099511627776 := root129_rdn_cert (102685577429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102685577429 : Int) * 1099511627776 = (102685577429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G034082P06AtanRatio) = q11EdgeS001G034082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G034082P06AtanUp_exact : rup q11EdgeS001G034082P06AtanRatio = q11EdgeS001G034082P06AtanUp := by
  have hBridge1 : q11EdgeS001G034082P06AtanRatio = N3.frac (8732999730000000000) (93509088509037783643) := rfl
  have hInt2 : 0 < (93509088509037783643 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102685577430 : Int)-1) * 93509088509037783643 < (8732999730000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89655001920173806152 rfl
  have hInt4 : (8732999730000000000 : Int) * 1099511627776 ≤ (102685577430 : Int) * 93509088509037783643 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3854086588863977490 rfl
  have hBridge5 : (rup q11EdgeS001G034082P06AtanRatio) = N3.frac (102685577430) 1099511627776 := root129_rup_cert (102685577430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G034082P06AtanUp = N3.frac (51342788715) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102685577430 : Int) * 549755813888 = (51342788715 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G034082P06AtanRatio) = q11EdgeS001G034082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G034082P06AtanH0 : Rat := ((8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G034082P06AtanH1 : Rat := ((2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G034082P06AtanH2 : Rat := ((1216848171732129366721771122307337804318155306574445547464223123960054361293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G034082P06AtanH3 : Rat := ((143714123734288136812521727626846885352616233962895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G034082P06AtanH4 : Rat := ((13203285065453576533517567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G034082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G034082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G034082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G034082P06AtanP1 : Rat := ((10544327811927154250041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G034082P06AtanP2 : Rat := ((111182849005380488409447943383871089148501681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G034082P06AtanP3 : Rat := ((1172348406976730823559510394084421375034309411383451220326382818921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G034082P06AtanP4 : Rat := ((12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G034082P06AtanP5 : Rat := ((130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G034082P06AtanP6 : Rat := ((1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G034082P06AtanH6_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 6 0 = q11EdgeS001G034082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G034082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G034082P06AtanH5_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 5 1 = q11EdgeS001G034082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10544327811927154250041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH6)) = q11EdgeS001G034082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 5 0 q11EdgeS001G034082P06AtanH6 q11EdgeS001G034082P06AtanH5 q11EdgeS001G034082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4b006c8615437a60 : q11EdgeS001G034082P06AtanH4 = N3.frac (13203285065453576533517567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanH4_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 4 2 = q11EdgeS001G034082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH4 = N3.frac (13203285065453576533517567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b006c8615437a60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10544327811927154250041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10544327811927154250041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH5) = N3.frac (-10544327811927154250041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10544327811927154250041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13203285065453576533517567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH5)) = N3.frac (13203285065453576533517567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13203285065453576533517567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13203285065453576533517567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH5)) = q11EdgeS001G034082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 4 1 q11EdgeS001G034082P06AtanH5 q11EdgeS001G034082P06AtanH4 q11EdgeS001G034082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51e77be38602383c : q11EdgeS001G034082P06AtanH3 = N3.frac (143714123734288136812521727626846885352616233962895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanH3_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 3 3 = q11EdgeS001G034082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH3 = N3.frac (143714123734288136812521727626846885352616233962895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51e77be38602383c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH4 = N3.frac (13203285065453576533517567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4b006c8615437a60
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10544327811927154250041 : Int) * (13203285065453576533517567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-139219765924464584234724401723590513331583970247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH4) = N3.frac (-139219765924464584234724401723590513331583970247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-139219765924464584234724401723590513331583970247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143714123734288136812521727626846885352616233962895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH4)) = N3.frac (143714123734288136812521727626846885352616233962895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143714123734288136812521727626846885352616233962895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143714123734288136812521727626846885352616233962895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH4)) = q11EdgeS001G034082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 3 2 q11EdgeS001G034082P06AtanH4 q11EdgeS001G034082P06AtanH3 q11EdgeS001G034082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0debbc80e279e9ff : q11EdgeS001G034082P06AtanH2 = N3.frac (1216848171732129366721771122307337804318155306574445547464223123960054361293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanH2_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 2 4 = q11EdgeS001G034082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH2 = N3.frac (1216848171732129366721771122307337804318155306574445547464223123960054361293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0debbc80e279e9ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH3 = N3.frac (143714123734288136812521727626846885352616233962895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51e77be38602383c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10544327811927154250041 : Int) * (143714123734288136812521727626846885352616233962895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1515368831858194735890809141500945430058206792071678102809994707146228695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH3) = N3.frac (-1515368831858194735890809141500945430058206792071678102809994707146228695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1515368831858194735890809141500945430058206792071678102809994707146228695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216848171732129366721771122307337804318155306574445547464223123960054361293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH3)) = N3.frac (1216848171732129366721771122307337804318155306574445547464223123960054361293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216848171732129366721771122307337804318155306574445547464223123960054361293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216848171732129366721771122307337804318155306574445547464223123960054361293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH3)) = q11EdgeS001G034082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 2 3 q11EdgeS001G034082P06AtanH3 q11EdgeS001G034082P06AtanH2 q11EdgeS001G034082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_06190d120758be22 : q11EdgeS001G034082P06AtanH1 = N3.frac (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanH1_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 1 5 = q11EdgeS001G034082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH1 = N3.frac (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06190d120758be22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH2 = N3.frac (1216848171732129366721771122307337804318155306574445547464223123960054361293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0debbc80e279e9ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10544327811927154250041 : Int) * (1216848171732129366721771122307337804318155306574445547464223123960054361293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12830846020087801677850253523068860467053711558804004222659722911775885114627496199009202674063013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH2) = N3.frac (-12830846020087801677850253523068860467053711558804004222659722911775885114627496199009202674063013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12830846020087801677850253523068860467053711558804004222659722911775885114627496199009202674063013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH2)) = N3.frac (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH2)) = q11EdgeS001G034082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 1 4 q11EdgeS001G034082P06AtanH2 q11EdgeS001G034082P06AtanH1 q11EdgeS001G034082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_adb10a82e10c4c4c : q11EdgeS001G034082P06AtanH0 = N3.frac (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanH0_exact : hsum (-q11EdgeS001G034082P06AtanDown ^ 2) 0 6 = q11EdgeS001G034082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge8 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (-10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G034082P06AtanH0 = N3.frac (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adb10a82e10c4c4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G034082P06AtanH1 = N3.frac (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_06190d120758be22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10544327811927154250041 : Int) * (2454234180468563343488399817102763831899070011763129945066173334122887898162012339077512007737682267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-25878249726096919124977199044072676930867367436062789873729751514691219621941461134413687280427689163911830528315929722947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH1) = N3.frac (-25878249726096919124977199044072676930867367436062789873729751514691219621941461134413687280427689163911830528315929722947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-25878249726096919124977199044072676930867367436062789873729751514691219621941461134413687280427689163911830528315929722947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH1)) = N3.frac (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G034082P06AtanDown ^ 2)) * q11EdgeS001G034082P06AtanH1)) = q11EdgeS001G034082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G034082P06AtanDown ^ 2) 0 5 q11EdgeS001G034082P06AtanH1 q11EdgeS001G034082P06AtanH0 q11EdgeS001G034082P06AtanH1_exact hBridge33
theorem q11EdgeS001G034082P06AtanP0_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G034082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G034082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3693b2867d039c1d : q11EdgeS001G034082P06AtanP1 = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP1_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G034082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP1 = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3693b2867d039c1d
  have hBridge2 : q11EdgeS001G034082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP0 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10544327811927154250041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10544327811927154250041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP0 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 0 q11EdgeS001G034082P06AtanP0 q11EdgeS001G034082P06AtanP1 q11EdgeS001G034082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8f1602f98d012dab : q11EdgeS001G034082P06AtanP2 = N3.frac (111182849005380488409447943383871089148501681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP2_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G034082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP2 = N3.frac (111182849005380488409447943383871089148501681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f1602f98d012dab
  have hBridge2 : q11EdgeS001G034082P06AtanP1 = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3693b2867d039c1d
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10544327811927154250041 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (111182849005380488409447943383871089148501681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP1 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (111182849005380488409447943383871089148501681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (111182849005380488409447943383871089148501681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (111182849005380488409447943383871089148501681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP1 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 1 q11EdgeS001G034082P06AtanP1 q11EdgeS001G034082P06AtanP2 q11EdgeS001G034082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_36f10602202af6d8 : q11EdgeS001G034082P06AtanP3 = N3.frac (1172348406976730823559510394084421375034309411383451220326382818921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP3_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G034082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP3 = N3.frac (1172348406976730823559510394084421375034309411383451220326382818921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36f10602202af6d8
  have hBridge2 : q11EdgeS001G034082P06AtanP2 = N3.frac (111182849005380488409447943383871089148501681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8f1602f98d012dab
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (111182849005380488409447943383871089148501681 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1172348406976730823559510394084421375034309411383451220326382818921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP2 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (1172348406976730823559510394084421375034309411383451220326382818921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1172348406976730823559510394084421375034309411383451220326382818921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1172348406976730823559510394084421375034309411383451220326382818921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP2 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 2 q11EdgeS001G034082P06AtanP2 q11EdgeS001G034082P06AtanP3 q11EdgeS001G034082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2171564c14edd9f5 : q11EdgeS001G034082P06AtanP4 = N3.frac (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP4_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G034082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP4 = N3.frac (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2171564c14edd9f5
  have hBridge2 : q11EdgeS001G034082P06AtanP3 = N3.frac (1172348406976730823559510394084421375034309411383451220326382818921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_36f10602202af6d8
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1172348406976730823559510394084421375034309411383451220326382818921 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP3 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP3 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 3 q11EdgeS001G034082P06AtanP3 q11EdgeS001G034082P06AtanP4 q11EdgeS001G034082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d10cdd6d0c80327a : q11EdgeS001G034082P06AtanP5 = N3.frac (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP5_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G034082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP5 = N3.frac (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d10cdd6d0c80327a
  have hBridge2 : q11EdgeS001G034082P06AtanP4 = N3.frac (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2171564c14edd9f5
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12361625912953237060776751380743180340177615868440929830604938719041291029653967259825761 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP4 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP4 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 4 q11EdgeS001G034082P06AtanP4 q11EdgeS001G034082P06AtanP5 q11EdgeS001G034082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a966a0af6a093c8d : q11EdgeS001G034082P06AtanP6 = N3.frac (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanP6_exact : (q11EdgeS001G034082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G034082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G034082P06AtanP6 = N3.frac (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a966a0af6a093c8d
  have hBridge2 : q11EdgeS001G034082P06AtanP5 = N3.frac (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d10cdd6d0c80327a
  have hBridge3 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102685577429 : Int) * (102685577429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10544327811927154250041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G034082P06AtanDown ^ 2) = (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanDown) := pow_two q11EdgeS001G034082P06AtanDown
  have hBridge10 : (q11EdgeS001G034082P06AtanDown ^ 2) = N3.frac (10544327811927154250041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130345035914592216685035747300790722372864530298799206324786905506141027388728644075375479433063292228287106201 : Int) * (10544327811927154250041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G034082P06AtanP5 * (q11EdgeS001G034082P06AtanDown ^ 2)) = N3.frac (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G034082P06AtanP5 * (q11EdgeS001G034082P06AtanDown ^ 2)) = q11EdgeS001G034082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G034082P06AtanDown ^ 2) 5 q11EdgeS001G034082P06AtanP5 q11EdgeS001G034082P06AtanP6 q11EdgeS001G034082P06AtanP5_exact hBridge19
def q11EdgeS001G034082P06AtanSeries : QI := ⟨((14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Rat) / (45045 * 2 ^ 520)), ((14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G034082P06AtanShifted : QI := ⟨((14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Rat) / (45045 * 2 ^ 520)), ((14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G034082P06AtanPositive : QI := ⟨((4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G034082P06AtanValue : QI := ⟨((1624720239445 : Rat) / 1099511627776), ((1624720239447 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cb912f746d1cf2ff : q11EdgeS001G034082P06AtanSeries.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_26552cae2eae6fd8 : q11EdgeS001G034082P06AtanSeries.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanSeries_exact : atser q11EdgeS001G034082P06AtanRatio = q11EdgeS001G034082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G034082P06AtanRatio q11EdgeS001G034082P06AtanDown q11EdgeS001G034082P06AtanUp q11EdgeS001G034082P06AtanH0 q11EdgeS001G034082P06AtanP6 q11EdgeS001G034082P06AtanSeries
    q11EdgeS001G034082P06AtanDown_exact q11EdgeS001G034082P06AtanUp_exact q11EdgeS001G034082P06AtanH0_exact q11EdgeS001G034082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06AtanDown = N3.frac (102685577429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G034082P06AtanUp = N3.frac (51342788715) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G034082P06AtanH0 = N3.frac (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_adb10a82e10c4c4c
  have hBridge7 : q11EdgeS001G034082P06AtanP6 = N3.frac (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a966a0af6a093c8d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102685577429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102685577429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G034082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (102685577429 : Int) * (8921617577845041344032782731946363467621563204717196682084504918898652790666413278257307461835249896761492660357254134824893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (916121452581734427896384538335612457729430962928005077946010326970698976539762909194204467557343015715466510920730018263391955508140097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) = N3.frac (916121452581734427896384538335612457729430962928005077946010326970698976539762909194204467557343015715466510920730018263391955508140097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102685577429 : Int) * (1374400787340878485136121614981845881602915990812984464713250566159935693626767467424879994627667355675190511373118811726818275604241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) = N3.frac (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat)) = N3.frac (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((916121452581734427896384538335612457729430962928005077946010326970698976539762909194204467557343015715466510920730018263391955508140097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) - ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat))) = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((916121452581734427896384538335612457729430962928005077946010326970698976539762909194204467557343015715466510920730018263391955508140097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (141131138466970340702325441699978861704680996606808968909886609293694163865572252603235749929372440276840457829930496850790671235371550966276389 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14397797413076422109603668242580448603499206997644383924641793721810218548112474740660157947173716688849337073423793017747631859507038147379834005112078996495821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) + ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat))) = N3.frac (14397797413076422109603668242580448603499206997644383924641793721810218548112474740660157947173716688849337073423793017747631859507038147379834005112078996495821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((51342788715 : Int) * 1099511627776 - (102685577429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G034082P06AtanUp - q11EdgeS001G034082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14397797413076422109603668242580448603499206997644383924641793721810218548112474740660157947173716688849337073423793017747631859507038147379834005112078996495821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) + ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P06AtanUp - q11EdgeS001G034082P06AtanDown)) = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G034082P06AtanSeries.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb912f746d1cf2ff
  have hBridge52 : q11EdgeS001G034082P06AtanSeries.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26552cae2eae6fd8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) - ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat))) = q11EdgeS001G034082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanH0) + ((q11EdgeS001G034082P06AtanDown * q11EdgeS001G034082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G034082P06AtanUp - q11EdgeS001G034082P06AtanDown)) = q11EdgeS001G034082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7b66927f57b08fb0 : q11EdgeS001G034082P06AtanShifted.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f9381a1d617d3400 : q11EdgeS001G034082P06AtanShifted.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanShifted_exact : atanS q11EdgeS001G034082P06AtanReduced = q11EdgeS001G034082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G034082P06AtanReduced q11EdgeS001G034082P06AtanRatio q11EdgeS001G034082P06AtanIndex q11EdgeS001G034082P06AtanSeries q11EdgeS001G034082P06AtanShifted
    q11EdgeS001G034082P06AtanIndex_exact q11EdgeS001G034082P06AtanRatio_exact q11EdgeS001G034082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06AtanSeries.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb912f746d1cf2ff
  have hBridge5 : q11EdgeS001G034082P06AtanSeries.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26552cae2eae6fd8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G034082P06AtanSeries.lo) = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G034082P06AtanSeries.hi) = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G034082P06AtanShifted.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b66927f57b08fb0
  have hBridge17 : q11EdgeS001G034082P06AtanShifted.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9381a1d617d3400
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G034082P06AtanSeries.lo) = q11EdgeS001G034082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G034082P06AtanSeries.hi) = q11EdgeS001G034082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G034082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7839cf3d8166c849 : q11EdgeS001G034082P06AtanPositive.lo = N3.frac (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb0ffa090f3ce5f4 : q11EdgeS001G034082P06AtanPositive.hi = N3.frac (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G034082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G034082P06AtanPositive_exact : atanP q11EdgeS001G034082P06AtanMagnitude = q11EdgeS001G034082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G034082P06AtanMagnitude q11EdgeS001G034082P06AtanReduced q11EdgeS001G034082P06AtanShifted q11EdgeS001G034082P06AtanPositive
    q11EdgeS001G034082P06AtanReduced_exact q11EdgeS001G034082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06AtanMagnitude = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt7 : (1 : Int) * 8732999730000000000 < (93509088509037783643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84776088779037783642 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G034082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G034082P06AtanShifted.lo = N3.frac (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7b66927f57b08fb0
  have hBridge24 : q11EdgeS001G034082P06AtanShifted.hi = N3.frac (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f9381a1d617d3400
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14397797413217041273052652112643032650715240173886829527978137347300669273358799610635294289532035877261832069264687421859995620835363601444307545923700837473741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P06AtanShifted.hi) = N3.frac (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14397797413075444070814092138119381488188226144132770485335308535655673033910069440104569531463176265102326522412674513374870441163862168028172880263882701120051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P06AtanShifted.lo) = N3.frac (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G034082P06AtanPositive.lo = N3.frac (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7839cf3d8166c849
  have hBridge46 : q11EdgeS001G034082P06AtanPositive.hi = N3.frac (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb0ffa090f3ce5f4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G034082P06AtanShifted.hi) = q11EdgeS001G034082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G034082P06AtanShifted.lo) = q11EdgeS001G034082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G034082P06AtanValue_exact : atanI q11EdgeS001G034082P06AtanArgument = q11EdgeS001G034082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G034082P06AtanArgument q11EdgeS001G034082P06AtanMagnitude q11EdgeS001G034082P06AtanPositive q11EdgeS001G034082P06AtanValue
    q11EdgeS001G034082P06AtanMagnitude_exact q11EdgeS001G034082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06AtanArgument = N3.frac (93509088509037783643) (8732999730000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8732999730000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8732999729999999999 rfl
  have hInt7 : (0 : Int) * 8732999730000000000 ≤ (93509088509037783643 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93509088509037783643 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G034082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G034082P06AtanPositive.lo = N3.frac (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7839cf3d8166c849
  have hBridge10 : q11EdgeS001G034082P06AtanPositive.hi = N3.frac (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb0ffa090f3ce5f4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1624720239445 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340443379403494856583862033098174085019522679748630764525053281157109247735472111424023454933192871726392826087268447816297898919178581067908852982164895680112748749737951232 rfl
  have hInt13 : (4357658403575990658099760120519310910663931450827179120934662915466880660577868987850607330563002298688184820665560925319347562360070740037759492914939510330738972319231936807 : Int) * 1099511627776 < ((1624720239445 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2608554219250139354111020564773809991212450139531566304320443912360697689445499195070314571243214183450840987643250420155905927503009569533834817523103942719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G034082P06AtanPositive.lo) = N3.frac (1624720239445) 1099511627776 := root129_rdn_cert (1624720239445 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1624720239447 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 360954355652151672827082748280771840352598381056211511181614402205018837907023588973709851833794598911065855736176981387535711078120201601933683740344051385878453218101428223 rfl
  have hInt17 : (4357658403578691410415503032831343790475321628239033148421894801269767322486288867512706343697180997310490829851084930437860783348116901146574496606296860239663713926152812249 : Int) * 1099511627776 ≤ (1624720239447 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2588043243001482537867799849591212235879374438223985557663882791312788099273947717520628174342612456266167957994341886584668115344067948999809986764924787014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G034082P06AtanPositive.hi) = N3.frac (1624720239447) 1099511627776 := root129_rup_cert (1624720239447 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G034082P06AtanValue.lo = N3.frac (1624720239445) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G034082P06AtanValue.hi = N3.frac (1624720239447) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624720239445 : Int) * 1099511627776 = (1624720239445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G034082P06AtanPositive.lo) = q11EdgeS001G034082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624720239447 : Int) * 1099511627776 = (1624720239447 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G034082P06AtanPositive.hi) = q11EdgeS001G034082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G034082P06 : EV := ⟨⟨((-401642006269 : Rat) / 549755813888), ((-803284012535 : Rat) / 1099511627776)⟩, ⟨((746411896265 : Rat) / 2199023255552), ((746411896267 : Rat) / 2199023255552)⟩, ⟨((1624720239445 : Rat) / 1099511627776), ((1624720239447 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G034082P06AtU_exact : edge q11EdgeS001G034082P06U q11EdgeS001G034082Y = q11EdgeS001G034082P06 := by
  refine q11Edge082_exact q11EdgeS001G034082P06U q11EdgeS001G034082Y q11EdgeS001G034082P06LogArgument q11EdgeS001G034082P06AtanArgument q11EdgeS001G034082P06LogValue q11EdgeS001G034082P06AtanValue q11EdgeS001G034082P06
    q11EdgeS001G034082P06LogArgument_exact q11EdgeS001G034082P06AtanArgument_exact q11EdgeS001G034082P06LogValue_exact q11EdgeS001G034082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G034082P06U = N3.frac (280527265527113350929) (200654437900266605000) := rfl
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
  have hInt18 : (0 : Int) * 200654437900266605000 ≤ (280527265527113350929 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280527265527113350929 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G034082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40130887580053321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40130887580053320 rfl
  have hInt22 : (0 : Int) * 40130887580053321 ≤ (5239799838000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5239799838000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G034082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G034082P06LogValue.lo = N3.frac (746411896265) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G034082P06LogValue.hi = N3.frac (746411896267) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746411896265 : Int) * (2199023255552 : Int) = (746411896265 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) = N3.frac (746411896265) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746411896267 : Int) * (2199023255552 : Int) = (746411896267 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) = N3.frac (746411896267) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G034082P06AtanValue.lo = N3.frac (1624720239445) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G034082P06AtanValue.hi = N3.frac (1624720239447) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746411896265 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452611359287 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452611359287) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (280527265527113350929 : Int) * (-1452611359287 : Int) * (441243775272400884815846440960000 : Int) = (-407497092494405301246300134227623 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) - (1 : Rat))) = N3.frac (-407497092494405301246300134227623) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5239799838000000 : Int) * (1624720239445 : Int) * (344721699431563191262380032 : Int) = (66509444120619001639921875 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.lo) = N3.frac (66509444120619001639921875) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441243775272400884815846440960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-407497092494405301246300134227623 : Int) * 344721699431563191262380032 + (66509444120619001639921875 : Int) * 441243775272400884815846440960000) * (441243775272400884815846440960000 : Int) = (-322365004020012979147200134227623 : Int) * 441243775272400884815846440960000 * 344721699431563191262380032 := rfl
  have hBridge57 : ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.lo)) = N3.frac (-322365004020012979147200134227623) (441243775272400884815846440960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746411896267 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452611359285 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452611359285) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200654437900266605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (280527265527113350929 : Int) * (-1452611359285 : Int) * (88248755054480176963169288192000 : Int) = (-81499418498768849343049181505153 : Int) * 200654437900266605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) - (1 : Rat))) = N3.frac (-81499418498768849343049181505153) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40130887580053321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5239799838000000 : Int) * (1624720239447 : Int) * (344721699431563191262380032 : Int) = (66509444120700873512390625 : Int) * 40130887580053321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.hi) = N3.frac (66509444120700873512390625) (344721699431563191262380032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344721699431563191262380032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (88248755054480176963169288192000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-81499418498768849343049181505153 : Int) * 344721699431563191262380032 + (66509444120700873512390625 : Int) * 88248755054480176963169288192000) * (88248755054480176963169288192000 : Int) = (-64473000803869425723877181505153 : Int) * 88248755054480176963169288192000 * 344721699431563191262380032 := rfl
  have hBridge77 : ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.hi)) = N3.frac (-64473000803869425723877181505153) (88248755054480176963169288192000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441243775272400884815846440960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-803284012538 : Int) * 441243775272400884815846440960000 ≤ (-322365004020012979147200134227623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168472340989522403735859523223552 rfl
  have hInt80 : (-322365004020012979147200134227623 : Int) * 1099511627776 < ((-803284012538 : Int)+1) * 441243775272400884815846440960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 272771434282878481079986917736447 rfl
  have hBridge81 : (rdn ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.lo))) = N3.frac (-803284012538) 1099511627776 := root129_rdn_cert (-803284012538 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (88248755054480176963169288192000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-803284012535 : Int)-1) * 88248755054480176963169288192000 < (-64473000803869425723877181505153 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3619037627449959678948012982271 rfl
  have hInt84 : (-64473000803869425723877181505153 : Int) * 1099511627776 ≤ (-803284012535 : Int) * 88248755054480176963169288192000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84629717427030217284221275209728 rfl
  have hBridge85 : (rup ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.hi))) = N3.frac (-803284012535) 1099511627776 := root129_rup_cert (-803284012535 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G034082P06.g.lo = N3.frac (-401642006269) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-803284012538 : Int) * 549755813888 = (-401642006269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.lo))) = q11EdgeS001G034082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G034082P06.g.hi = N3.frac (-803284012535) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-803284012535 : Int) * 1099511627776 = (-803284012535 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G034082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G034082Y * q11EdgeS001G034082P06AtanValue.hi))) = q11EdgeS001G034082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G034082P06.l.lo = N3.frac (746411896265) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746411896265 : Int) * 2199023255552 = (746411896265 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.lo) = q11EdgeS001G034082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G034082P06.l.hi = N3.frac (746411896267) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746411896267 : Int) * 2199023255552 = (746411896267 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G034082P06LogValue.hi) = q11EdgeS001G034082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G034082P06.a.lo = N3.frac (1624720239445) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1624720239445 : Int) * 1099511627776 = (1624720239445 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G034082P06AtanValue.lo = q11EdgeS001G034082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G034082P06.a.hi = N3.frac (1624720239447) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1624720239447 : Int) * 1099511627776 = (1624720239447 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G034082P06AtanValue.hi = q11EdgeS001G034082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G034082P06_exact : edge (q11EdgeS001G034082X - pinnedEdge 6) q11EdgeS001G034082Y = q11EdgeS001G034082P06 := by
  rw [q11EdgeS001G034082P06U_exact]
  exact q11EdgeS001G034082P06AtU_exact

end Li2Lean.P0.Q11Data
end
