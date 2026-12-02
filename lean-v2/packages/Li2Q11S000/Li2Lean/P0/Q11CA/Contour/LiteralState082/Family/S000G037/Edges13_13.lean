/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G037.Coordinates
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
def q11EdgeS000G037082F04U : Rat := ((8637500505117147784381 : Rat) / 1251034646447456845000)
def q11EdgeS000G037082F04LogArgument : Rat := ((74613197212692868669595385828195377267553161 : Rat) / 1565087686611913347569921368137354025000000)
def q11EdgeS000G037082F04AtanArgument : Rat := ((8637500505117147784381 : Rat) / 82354336825000000000)
theorem q11EdgeS000G037082F04U_exact : q11EdgeS000G037082X + frequencyEdge 4 = q11EdgeS000G037082F04U := by
  have hBridge1 : q11EdgeS000G037082X = N3.frac (3007844596103591981881) (1251034646447456845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007844596103591981881 : Int) * 2 + (9 : Int) * 1251034646447456845000) * (1251034646447456845000 : Int) = (8637500505117147784381 : Int) * 1251034646447456845000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G037082X + frequencyEdge 4) = N3.frac (8637500505117147784381) (1251034646447456845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G037082F04U = N3.frac (8637500505117147784381) (1251034646447456845000) := rfl
  have hInt9 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8637500505117147784381 : Int) * 1251034646447456845000 = (8637500505117147784381 : Int) * 1251034646447456845000 := rfl
  have hBridge12 : (q11EdgeS000G037082X + frequencyEdge 4) = q11EdgeS000G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G037082F04LogArgument_exact : q11EdgeS000G037082F04U ^ 2 + q11EdgeS000G037082Y ^ 2 = q11EdgeS000G037082F04LogArgument := by
  have hBridge1 : q11EdgeS000G037082F04U = N3.frac (8637500505117147784381) (1251034646447456845000) := rfl
  have hInt2 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8637500505117147784381 : Int) * (8637500505117147784381 : Int) * (1565087686611913347569921368137354025000000 : Int) = (74606414975898983118514760828195377267553161 : Int) * 1251034646447456845000 * 1251034646447456845000 := rfl
  have hBridge6 : (q11EdgeS000G037082F04U * q11EdgeS000G037082F04U) = N3.frac (74606414975898983118514760828195377267553161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04U ^ 2) = (q11EdgeS000G037082F04U * q11EdgeS000G037082F04U) := pow_two q11EdgeS000G037082F04U
  have hBridge8 : (q11EdgeS000G037082F04U ^ 2) = N3.frac (74606414975898983118514760828195377267553161) (1565087686611913347569921368137354025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt10 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16470867365000000 : Int) * (16470867365000000 : Int) * (62603507464476533902796854725494161 : Int) = (271289471755422043225000000000000 : Int) * 250206929289491369 * 250206929289491369 := rfl
  have hBridge14 : (q11EdgeS000G037082Y * q11EdgeS000G037082Y) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G037082Y ^ 2) = (q11EdgeS000G037082Y * q11EdgeS000G037082Y) := pow_two q11EdgeS000G037082Y
  have hBridge16 : (q11EdgeS000G037082Y ^ 2) = N3.frac (271289471755422043225000000000000) (62603507464476533902796854725494161) := hBridge15.trans hBridge14
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62603507464476533902796854725494161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74606414975898983118514760828195377267553161 : Int) * 62603507464476533902796854725494161 + (271289471755422043225000000000000 : Int) * 1565087686611913347569921368137354025000000) * (1565087686611913347569921368137354025000000 : Int) = (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 * 62603507464476533902796854725494161 := rfl
  have hBridge21 : ((q11EdgeS000G037082F04U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G037082F04LogArgument = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := rfl
  have hInt23 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 = (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 := rfl
  have hBridge26 : ((q11EdgeS000G037082F04U ^ 2) + (q11EdgeS000G037082Y ^ 2)) = q11EdgeS000G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G037082F04AtanArgument_exact : q11EdgeS000G037082F04U / q11EdgeS000G037082Y = q11EdgeS000G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS000G037082F04U = N3.frac (8637500505117147784381) (1251034646447456845000) := rfl
  have hBridge2 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
  have hInt3 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (16470867365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8637500505117147784381 : Int) * 250206929289491369 * (82354336825000000000 : Int) = (8637500505117147784381 : Int) * 1251034646447456845000 * (16470867365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G037082F04U / q11EdgeS000G037082Y) = N3.frac (8637500505117147784381) (82354336825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G037082F04AtanArgument = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hInt10 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8637500505117147784381 : Int) * 82354336825000000000 = (8637500505117147784381 : Int) * 82354336825000000000 := rfl
  have hBridge13 : (q11EdgeS000G037082F04U / q11EdgeS000G037082Y) = q11EdgeS000G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G037082F04LogK : Int := 6
def q11EdgeS000G037082F04LogDown : Rat := ((819024377023 : Rat) / 1099511627776)
def q11EdgeS000G037082F04LogUp : Rat := ((12797255891 : Rat) / 17179869184)
def q11EdgeS000G037082F04LogY : Rat := ((-280487250753 : Rat) / 1918536004799)
theorem q11EdgeS000G037082F04LogK_exact : logRed q11EdgeS000G037082F04LogArgument = q11EdgeS000G037082F04LogK := by
  have hBridge1 : q11EdgeS000G037082F04LogArgument = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := rfl
  have hInt2 : (1565087686611913347569921368137354025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-774004194768574557359027871190783655303559 : Int) * 74613197212692868669595385828195377267553161 + (36899483729718584465555213593094952198554185 : Int) * 1565087686611913347569921368137354025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G037082F04LogArgument.num = (74613197212692868669595385828195377267553161 : Int) ∧ q11EdgeS000G037082F04LogArgument.den = (1565087686611913347569921368137354025000000 : Nat) := N3.canonical hInt2 (-774004194768574557359027871190783655303559) (36899483729718584465555213593094952198554185) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74613197212692868669595385828195377267553161 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74613197212692868669595385828195377267553161 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74613197212692868669595385828195377267553161 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565087686611913347569921368137354025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565087686611913347569921368137354025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565087686611913347569921368137354025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50082805971581227122237483780395328800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74613197212692868669595385828195377267553161 : Int) * 1 * (50082805971581227122237483780395328800000000 : Int) = (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS000G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (74613197212692868669595385828195377267553161) (50082805971581227122237483780395328800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50082805971581227122237483780395328800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50082805971581227122237483780395328799999999 rfl
  have hInt41 : (4 : Int) * 50082805971581227122237483780395328800000000 < (74613197212692868669595385828195377267553161 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23508367751753697519836222363004816602659482 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G037082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS000G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74613197212692868669595385828195377267553161 : Int) - (Nat.log2 1565087686611913347569921368137354025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G037082F04LogArgument (5) he hBridge42
theorem q11EdgeS000G037082F04LogDown_exact : rdn (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK) = q11EdgeS000G037082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogArgument = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100165611943162454244474967560790657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74613197212692868669595385828195377267553161 : Int) * 1 * (100165611943162454244474967560790657600000000 : Int) = (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK) = N3.frac (74613197212692868669595385828195377267553161) (100165611943162454244474967560790657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100165611943162454244474967560790657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (819024377023 : Int) * 100165611943162454244474967560790657600000000 ≤ (74613197212692868669595385828195377267553161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23444547188961745063158913847302794924199936 rfl
  have hInt18 : (74613197212692868669595385828195377267553161 : Int) * 1099511627776 < ((819024377023 : Int)+1) * 100165611943162454244474967560790657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76721064754200709181316053713487862675800063 rfl
  have hBridge19 : (rdn (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK)) = N3.frac (819024377023) 1099511627776 := root129_rdn_cert (819024377023 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F04LogDown = N3.frac (819024377023) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819024377023 : Int) * 1099511627776 = (819024377023 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK)) = q11EdgeS000G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F04LogUp_exact : rup (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK) = q11EdgeS000G037082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS000G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS000G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogArgument = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := rfl
  have hInt10 : (1565087686611913347569921368137354025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100165611943162454244474967560790657600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74613197212692868669595385828195377267553161 : Int) * 1 * (100165611943162454244474967560790657600000000 : Int) = (74613197212692868669595385828195377267553161 : Int) * 1565087686611913347569921368137354025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK) = N3.frac (74613197212692868669595385828195377267553161) (100165611943162454244474967560790657600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100165611943162454244474967560790657600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((819024377024 : Int)-1) * 100165611943162454244474967560790657600000000 < (74613197212692868669595385828195377267553161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23444547188961745063158913847302794924199935 rfl
  have hInt18 : (74613197212692868669595385828195377267553161 : Int) * 1099511627776 ≤ (819024377024 : Int) * 100165611943162454244474967560790657600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76721064754200709181316053713487862675800064 rfl
  have hBridge19 : (rup (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK)) = N3.frac (819024377024) 1099511627776 := root129_rup_cert (819024377024 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G037082F04LogUp = N3.frac (12797255891) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (819024377024 : Int) * 17179869184 = (12797255891 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G037082F04LogArgument / pow2z q11EdgeS000G037082F04LogK)) = q11EdgeS000G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G037082F04LogY_exact : logCoordinate q11EdgeS000G037082F04LogDown = q11EdgeS000G037082F04LogY := by
  have hBridge1 : q11EdgeS000G037082F04LogDown = N3.frac (819024377023) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((819024377023 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280487250753 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G037082F04LogDown - (1 : Rat)) = N3.frac (-280487250753) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((819024377023 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918536004799 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G037082F04LogDown + (1 : Rat)) = N3.frac (1918536004799) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280487250753 : Int) * 1099511627776 * (1918536004799 : Int) = (-280487250753 : Int) * 1099511627776 * (1918536004799 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G037082F04LogDown - (1 : Rat)) / (q11EdgeS000G037082F04LogDown + (1 : Rat))) = N3.frac (-280487250753) (1918536004799) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G037082F04LogDown = ((q11EdgeS000G037082F04LogDown - (1 : Rat)) / (q11EdgeS000G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G037082F04LogDown = N3.frac (-280487250753) (1918536004799) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt23 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280487250753 : Int) * 1918536004799 = (-280487250753 : Int) * 1918536004799 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G037082F04LogDown = q11EdgeS000G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G037082F04LogH0 : Rat := ((261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652 : Rat) / 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385)
def q11EdgeS000G037082F04LogH1 : Rat := ((71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089 : Rat) / 212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155)
def q11EdgeS000G037082F04LogH2 : Rat := ((3899431012477505009424637498605647077564266827924975976776949489894565753952 : Rat) / 19199081540288034543950937157683570187548311616885104539929958478036484912385)
def q11EdgeS000G037082F04LogH3 : Rat := ((151550418276257927821539392222918926460021518963255 : Rat) / 1043207116152218561846969656696483516826149619001677)
def q11EdgeS000G037082F04LogH4 : Rat := ((41196642299325980752937492 : Rat) / 364397259769300746552009699)
def q11EdgeS000G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F04LogP1 : Rat := ((78673097834976299067009 : Rat) / 3680780401710108551030401)
def q11EdgeS000G037082F04LogP2 : Rat := ((6189456322951752435585037117385254643872206081 : Rat) / 13548144365613228075934670866188097621118826220801)
def q11EdgeS000G037082F04LogP3 : Rat := ((486943702840895879459920159858354695975144756526349047909906876281729 : Rat) / 49867744260488401412859577032944338149476134069831440363454437605289571201)
def q11EdgeS000G037082F04LogP4 : Rat := ((38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561 : Rat) / 183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601)
def q11EdgeS000G037082F04LogP5 : Rat := ((3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049 : Rat) / 675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001)
def q11EdgeS000G037082F04LogP6 : Rat := ((237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441 : Rat) / 2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401)
theorem q11EdgeS000G037082F04LogH6_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 6 0 = q11EdgeS000G037082F04LogH6 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G037082F04LogH5_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 5 1 = q11EdgeS000G037082F04LogH5 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3680780401710108551030401 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH6)) = q11EdgeS000G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 5 0 q11EdgeS000G037082F04LogH6 q11EdgeS000G037082F04LogH5 q11EdgeS000G037082F04LogH6_exact hBridge32
theorem q11EdgeS000G037082F04LogH4_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 4 2 = q11EdgeS000G037082F04LogH4 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH4 = N3.frac (41196642299325980752937492) (364397259769300746552009699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40488584418811194061334411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (1 : Int) * (40488584418811194061334411 : Int) = (78673097834976299067009 : Int) * 3680780401710108551030401 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH5) = N3.frac (78673097834976299067009) (40488584418811194061334411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40488584418811194061334411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364397259769300746552009699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40488584418811194061334411 + (78673097834976299067009 : Int) * 9) * (364397259769300746552009699 : Int) = (41196642299325980752937492 : Int) * 9 * 40488584418811194061334411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH5)) = N3.frac (41196642299325980752937492) (364397259769300746552009699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364397259769300746552009699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364397259769300746552009699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41196642299325980752937492 : Int) * 364397259769300746552009699 = (41196642299325980752937492 : Int) * 364397259769300746552009699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH5)) = q11EdgeS000G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 4 1 q11EdgeS000G037082F04LogH5 q11EdgeS000G037082F04LogH4 q11EdgeS000G037082F04LogH5_exact hBridge32
theorem q11EdgeS000G037082F04LogH3_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 3 3 = q11EdgeS000G037082F04LogH3 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH3 = N3.frac (151550418276257927821539392222918926460021518963255) (1043207116152218561846969656696483516826149619001677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH4 = N3.frac (41196642299325980752937492) (364397259769300746552009699) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364397259769300746552009699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149029588021745508835281379528069073832307088428811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (41196642299325980752937492 : Int) * (149029588021745508835281379528069073832307088428811 : Int) = (360118607787488426608287527835693232530632933492 : Int) * 3680780401710108551030401 * 364397259769300746552009699 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH4) = N3.frac (360118607787488426608287527835693232530632933492) (149029588021745508835281379528069073832307088428811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149029588021745508835281379528069073832307088428811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1043207116152218561846969656696483516826149619001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149029588021745508835281379528069073832307088428811 + (360118607787488426608287527835693232530632933492 : Int) * 7) * (1043207116152218561846969656696483516826149619001677 : Int) = (151550418276257927821539392222918926460021518963255 : Int) * 7 * 149029588021745508835281379528069073832307088428811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH4)) = N3.frac (151550418276257927821539392222918926460021518963255) (1043207116152218561846969656696483516826149619001677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1043207116152218561846969656696483516826149619001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1043207116152218561846969656696483516826149619001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151550418276257927821539392222918926460021518963255 : Int) * 1043207116152218561846969656696483516826149619001677 = (151550418276257927821539392222918926460021518963255 : Int) * 1043207116152218561846969656696483516826149619001677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH4)) = q11EdgeS000G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 3 2 q11EdgeS000G037082F04LogH4 q11EdgeS000G037082F04LogH3 q11EdgeS000G037082F04LogH4_exact hBridge32
theorem q11EdgeS000G037082F04LogH2_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 2 4 = q11EdgeS000G037082F04LogH2 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH2 = N3.frac (3899431012477505009424637498605647077564266827924975976776949489894565753952) (19199081540288034543950937157683570187548311616885104539929958478036484912385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH3 = N3.frac (151550418276257927821539392222918926460021518963255) (1043207116152218561846969656696483516826149619001677) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1043207116152218561846969656696483516826149619001677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3839816308057606908790187431536714037509662323377020907985991695607296982477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (151550418276257927821539392222918926460021518963255 : Int) * (3839816308057606908790187431536714037509662323377020907985991695607296982477 : Int) = (11922940883979620126890013413786608010920900909591013758191558857453754295 : Int) * 3680780401710108551030401 * 1043207116152218561846969656696483516826149619001677 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH3) = N3.frac (11922940883979620126890013413786608010920900909591013758191558857453754295) (3839816308057606908790187431536714037509662323377020907985991695607296982477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3839816308057606908790187431536714037509662323377020907985991695607296982477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19199081540288034543950937157683570187548311616885104539929958478036484912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3839816308057606908790187431536714037509662323377020907985991695607296982477 + (11922940883979620126890013413786608010920900909591013758191558857453754295 : Int) * 5) * (19199081540288034543950937157683570187548311616885104539929958478036484912385 : Int) = (3899431012477505009424637498605647077564266827924975976776949489894565753952 : Int) * 5 * 3839816308057606908790187431536714037509662323377020907985991695607296982477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH3)) = N3.frac (3899431012477505009424637498605647077564266827924975976776949489894565753952) (19199081540288034543950937157683570187548311616885104539929958478036484912385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19199081540288034543950937157683570187548311616885104539929958478036484912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19199081540288034543950937157683570187548311616885104539929958478036484912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3899431012477505009424637498605647077564266827924975976776949489894565753952 : Int) * 19199081540288034543950937157683570187548311616885104539929958478036484912385 = (3899431012477505009424637498605647077564266827924975976776949489894565753952 : Int) * 19199081540288034543950937157683570187548311616885104539929958478036484912385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH3)) = q11EdgeS000G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 2 3 q11EdgeS000G037082F04LogH3 q11EdgeS000G037082F04LogH2 q11EdgeS000G037082F04LogH3_exact hBridge32
theorem q11EdgeS000G037082F04LogH1_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 1 5 = q11EdgeS000G037082F04LogH1 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH1 = N3.frac (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089) (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH2 = N3.frac (3899431012477505009424637498605647077564266827924975976776949489894565753952) (19199081540288034543950937157683570187548311616885104539929958478036484912385) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19199081540288034543950937157683570187548311616885104539929958478036484912385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (3899431012477505009424637498605647077564266827924975976776949489894565753952 : Int) * (70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385 : Int) = (306780317545383437190037346356088508459876479356067199393412941208127640143492851159330540254569568 : Int) * 3680780401710108551030401 * 19199081540288034543950937157683570187548311616885104539929958478036484912385 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH2) = N3.frac (306780317545383437190037346356088508459876479356067199393412941208127640143492851159330540254569568) (70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385 + (306780317545383437190037346356088508459876479356067199393412941208127640143492851159330540254569568 : Int) * 3) * (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 : Int) = (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089 : Int) * 3 * 70667603064326521417874038206133574044341110622988781481444718018498591147885974460342861481956416385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH2)) = N3.frac (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089) (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089 : Int) * 212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 = (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089 : Int) * 212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH2)) = q11EdgeS000G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 1 4 q11EdgeS000G037082F04LogH2 q11EdgeS000G037082F04LogH1 q11EdgeS000G037082F04LogH2_exact hBridge32
theorem q11EdgeS000G037082F04LogH0_exact : hsum (q11EdgeS000G037082F04LogY ^ 2) 0 6 = q11EdgeS000G037082F04LogH0 := by
  have hBridge1 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt2 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge6 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge8 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G037082F04LogH0 = N3.frac (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652) (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G037082F04LogH1 = N3.frac (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089) (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155) := rfl
  have hInt19 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78673097834976299067009 : Int) * (71587944016962671729444150245201839569720740061056983079624956842122974068316453013820853102720125089 : Int) * (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) = (1877348441150436823816479596919731892634658540477742673266834594647796858686100619373977928134800112571356352730146157696267 : Int) * 3680780401710108551030401 * 212002809192979564253622114618400722133023331868966344444334154055495773443657923381028584445869249155 := rfl
  have hBridge23 : ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH1) = N3.frac (1877348441150436823816479596919731892634658540477742673266834594647796858686100619373977928134800112571356352730146157696267) (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 + (1877348441150436823816479596919731892634658540477742673266834594647796858686100619373977928134800112571356352730146157696267 : Int) * 1) * (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) = (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652 : Int) * 1 * 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH1)) = N3.frac (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652) (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652 : Int) * 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 = (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652 : Int) * 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G037082F04LogY ^ 2) * q11EdgeS000G037082F04LogH1)) = q11EdgeS000G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 0 5 q11EdgeS000G037082F04LogH1 q11EdgeS000G037082F04LogH0 q11EdgeS000G037082F04LogH1_exact hBridge32
theorem q11EdgeS000G037082F04LogP0_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F04LogP0 := by
  have hBridge1 : q11EdgeS000G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G037082F04LogP1_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F04LogP1 := by
  have hBridge1 : q11EdgeS000G037082F04LogP1 = N3.frac (78673097834976299067009) (3680780401710108551030401) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78673097834976299067009 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP0 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78673097834976299067009 : Int) * 3680780401710108551030401 = (78673097834976299067009 : Int) * 3680780401710108551030401 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP0 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 0 q11EdgeS000G037082F04LogP0 q11EdgeS000G037082F04LogP1 q11EdgeS000G037082F04LogP0_exact hBridge19
theorem q11EdgeS000G037082F04LogP2_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F04LogP2 := by
  have hBridge1 : q11EdgeS000G037082F04LogP2 = N3.frac (6189456322951752435585037117385254643872206081) (13548144365613228075934670866188097621118826220801) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP1 = N3.frac (78673097834976299067009) (3680780401710108551030401) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13548144365613228075934670866188097621118826220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78673097834976299067009 : Int) * (78673097834976299067009 : Int) * (13548144365613228075934670866188097621118826220801 : Int) = (6189456322951752435585037117385254643872206081 : Int) * 3680780401710108551030401 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP1 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (6189456322951752435585037117385254643872206081) (13548144365613228075934670866188097621118826220801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13548144365613228075934670866188097621118826220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13548144365613228075934670866188097621118826220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6189456322951752435585037117385254643872206081 : Int) * 13548144365613228075934670866188097621118826220801 = (6189456322951752435585037117385254643872206081 : Int) * 13548144365613228075934670866188097621118826220801 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP1 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 1 q11EdgeS000G037082F04LogP1 q11EdgeS000G037082F04LogP2 q11EdgeS000G037082F04LogP1_exact hBridge19
theorem q11EdgeS000G037082F04LogP3_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F04LogP3 := by
  have hBridge1 : q11EdgeS000G037082F04LogP3 = N3.frac (486943702840895879459920159858354695975144756526349047909906876281729) (49867744260488401412859577032944338149476134069831440363454437605289571201) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP2 = N3.frac (6189456322951752435585037117385254643872206081) (13548144365613228075934670866188097621118826220801) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (13548144365613228075934670866188097621118826220801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49867744260488401412859577032944338149476134069831440363454437605289571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6189456322951752435585037117385254643872206081 : Int) * (78673097834976299067009 : Int) * (49867744260488401412859577032944338149476134069831440363454437605289571201 : Int) = (486943702840895879459920159858354695975144756526349047909906876281729 : Int) * 13548144365613228075934670866188097621118826220801 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP2 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (486943702840895879459920159858354695975144756526349047909906876281729) (49867744260488401412859577032944338149476134069831440363454437605289571201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49867744260488401412859577032944338149476134069831440363454437605289571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49867744260488401412859577032944338149476134069831440363454437605289571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (486943702840895879459920159858354695975144756526349047909906876281729 : Int) * 49867744260488401412859577032944338149476134069831440363454437605289571201 = (486943702840895879459920159858354695975144756526349047909906876281729 : Int) * 49867744260488401412859577032944338149476134069831440363454437605289571201 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP2 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 2 q11EdgeS000G037082F04LogP2 q11EdgeS000G037082F04LogP3 q11EdgeS000G037082F04LogP2_exact hBridge19
theorem q11EdgeS000G037082F04LogP4_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F04LogP4 := by
  have hBridge1 : q11EdgeS000G037082F04LogP4 = N3.frac (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561) (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP3 = N3.frac (486943702840895879459920159858354695975144756526349047909906876281729) (49867744260488401412859577032944338149476134069831440363454437605289571201) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (49867744260488401412859577032944338149476134069831440363454437605289571201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (486943702840895879459920159858354695975144756526349047909906876281729 : Int) * (78673097834976299067009 : Int) * (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 : Int) = (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561 : Int) * 49867744260488401412859577032944338149476134069831440363454437605289571201 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP3 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561) (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561 : Int) * 183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 = (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561 : Int) * 183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP3 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 3 q11EdgeS000G037082F04LogP3 q11EdgeS000G037082F04LogP4 q11EdgeS000G037082F04LogP3_exact hBridge19
theorem q11EdgeS000G037082F04LogP5_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F04LogP5 := by
  have hBridge1 : q11EdgeS000G037082F04LogP5 = N3.frac (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049) (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP4 = N3.frac (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561) (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38309369573727427943727244208251691157605231285783896318299249934741317288476911613733378561 : Int) * (78673097834976299067009 : Int) * (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 : Int) = (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049 : Int) * 183552215751497458228244255080866426089197689929840990860895371476619717267236297299591848005081601 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP4 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049) (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049 : Int) * 675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 = (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049 : Int) * 675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP4 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 4 q11EdgeS000G037082F04LogP4 q11EdgeS000G037082F04LogP5 q11EdgeS000G037082F04LogP4_exact hBridge19
theorem q11EdgeS000G037082F04LogP6_exact : (q11EdgeS000G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F04LogP6 := by
  have hBridge1 : q11EdgeS000G037082F04LogP6 = N3.frac (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441) (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401) := rfl
  have hBridge2 : q11EdgeS000G037082F04LogP5 = N3.frac (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049) (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001) := rfl
  have hBridge3 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hInt4 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge8 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge10 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge9.trans hBridge8
  have hInt11 : (675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3013916780470122216438571990146929352412719899072890490910317770025474118323332120441920560036036790954385702994049 : Int) * (78673097834976299067009 : Int) * (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 : Int) = (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441 : Int) * 675615398428577328613553045796200640725179234161695972775368177294948035812435880531074462311134936119007629094072636752001 * 3680780401710108551030401 := rfl
  have hBridge15 : (q11EdgeS000G037082F04LogP5 * (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441) (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441 : Int) * 2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 = (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441 : Int) * 2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 := rfl
  have hBridge19 : (q11EdgeS000G037082F04LogP5 * (q11EdgeS000G037082F04LogY ^ 2)) = q11EdgeS000G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04LogY ^ 2) 5 q11EdgeS000G037082F04LogP5 q11EdgeS000G037082F04LogP6 q11EdgeS000G037082F04LogP5_exact hBridge19
def q11EdgeS000G037082F04LogPositive : QI := ⟨((2124462923277 : Rat) / 549755813888), ((4248925846619 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F04LogPositive_exact : logPos q11EdgeS000G037082F04LogArgument q11EdgeS000G037082F04LogK = q11EdgeS000G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G037082F04LogArgument q11EdgeS000G037082F04LogK q11EdgeS000G037082F04LogDown q11EdgeS000G037082F04LogUp q11EdgeS000G037082F04LogY q11EdgeS000G037082F04LogH0 q11EdgeS000G037082F04LogP6 q11EdgeS000G037082F04LogPositive
    q11EdgeS000G037082F04LogDown_exact q11EdgeS000G037082F04LogUp_exact q11EdgeS000G037082F04LogY_exact q11EdgeS000G037082F04LogH0_exact q11EdgeS000G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04LogDown = N3.frac (819024377023) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082F04LogUp = N3.frac (12797255891) (17179869184) := rfl
  have hBridge6 : q11EdgeS000G037082F04LogY = N3.frac (-280487250753) (1918536004799) := rfl
  have hBridge7 : q11EdgeS000G037082F04LogH0 = N3.frac (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652) (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385) := rfl
  have hBridge8 : q11EdgeS000G037082F04LogP6 = N3.frac (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441) (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (819024377023 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 819024377022 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918536004799 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918536004798 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280487250753 : Int) * 1 < (0 : Int) * 1918536004799 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280487250752 rfl
  have hBridge16 : q11EdgeS000G037082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G037082F04LogY) = N3.frac (280487250753) (1918536004799) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280487250753) (1918536004799))
  have hInt18 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280487250753 : Int) * (261989276836152708340034402228456978571828663692730692191783582853202790646473914623837645917921750518389293553948111307216652 : Int) * (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) = (-73484651986539099199971303766499674540949254214935860604096060970055042329216891866369863461741344894284165518736770429378031688021138956 : Int) * 1918536004799 * 260111928395002271516217922631537246679194005152252949518516748258554993787787814004463667989786950405817937201217965149520385 := rfl
  have hBridge22 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0) = N3.frac (-73484651986539099199971303766499674540949254214935860604096060970055042329216891866369863461741344894284165518736770429378031688021138956) (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-73484651986539099199971303766499674540949254214935860604096060970055042329216891866369863461741344894284165518736770429378031688021138956 : Int) * (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) = (-146969303973078198399942607532999349081898508429871721208192121940110084658433783732739726923482689788568331037473540858756063376042277912 : Int) * 1 * 499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) = N3.frac (-146969303973078198399942607532999349081898508429871721208192121940110084658433783732739726923482689788568331037473540858756063376042277912) (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4770999830415294753035468174737798765197202869821225805848183470861556219066566031417167216391954981801126410412840603836566446498047311250594116520747682942399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280487250753 : Int) * (237114169736402709788624446624390637973792904033386894489124629271603409217053983764283833555154681679913070133448448829299684616579229441 : Int) * (4770999830415294753035468174737798765197202869821225805848183470861556219066566031417167216391954981801126410412840603836566446498047311250594116520747682942399 : Int) = (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 1918536004799 * 2486791917629473901105646661481358930324039456750439112376742563374139790670630718416965018487502897042119620120606830874048892037202678690448582401 := rfl
  have hBridge32 : ((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) = N3.frac (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073) (4770999830415294753035468174737798765197202869821225805848183470861556219066566031417167216391954981801126410412840603836566446498047311250594116520747682942399) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918536004799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280487250753 : Int) * (-280487250753 : Int) * (3680780401710108551030401 : Int) = (78673097834976299067009 : Int) * 1918536004799 * 1918536004799 := rfl
  have hBridge37 : (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) = N3.frac (78673097834976299067009) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G037082F04LogY ^ 2) = (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogY) := pow_two q11EdgeS000G037082F04LogY
  have hBridge39 : (q11EdgeS000G037082F04LogY ^ 2) = N3.frac (78673097834976299067009) (3680780401710108551030401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3680780401710108551030401 - (78673097834976299067009 : Int) * 1) * (3680780401710108551030401 : Int) = (3602107303875132251963392 : Int) * 1 * 3680780401710108551030401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2)) = N3.frac (3602107303875132251963392) (3680780401710108551030401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4770999830415294753035468174737798765197202869821225805848183470861556219066566031417167216391954981801126410412840603836566446498047311250594116520747682942399 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3680780401710108551030401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4669024353623870662431686360318044086910532246602901001338179797214868071992078429984268759151042485935945471431145970072826952041965401813997870173074864734208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3602107303875132251963392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 3680780401710108551030401 * (4669024353623870662431686360318044086910532246602901001338179797214868071992078429984268759151042485935945471431145970072826952041965401813997870173074864734208 : Int) = (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 4770999830415294753035468174737798765197202869821225805848183470861556219066566031417167216391954981801126410412840603836566446498047311250594116520747682942399 * (3602107303875132251963392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))) = N3.frac (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073) (4669024353623870662431686360318044086910532246602901001338179797214868071992078429984268759151042485935945471431145970072826952041965401813997870173074864734208) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4669024353623870662431686360318044086910532246602901001338179797214868071992078429984268759151042485935945471431145970072826952041965401813997870173074864734208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * (2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 : Int) = (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 1 * 4669024353623870662431686360318044086910532246602901001338179797214868071992078429984268759151042485935945471431145970072826952041965401813997870173074864734208 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2)))) = N3.frac (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073) (2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS000G037082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS000G037082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G037082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((12797255891 : Int) * 1099511627776 - (819024377023 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (819024377023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (819024377023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (819024377023 : Int) = (1 : Int) * 1099511627776 * (819024377023 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) / q11EdgeS000G037082F04LogDown) = N3.frac (1) (819024377023) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-146969303973078198399942607532999349081898508429871721208192121940110084658433783732739726923482689788568331037473540858756063376042277912 : Int) * 2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 - (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615) * (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) = (-264699601669040124010802559564217124691220182702512606366546946520486322245064491455965208737511783369626689472120114588278569703107378314359221313018206559441857 : Int) * 499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 * 2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) = N3.frac (-264699601669040124010802559564217124691220182702512606366546946520486322245064491455965208737511783369626689472120114588278569703107378314359221313018206559441857) (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G037082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-264699601669040124010802559564217124691220182702512606366546946520486322245064491455965208737511783369626689472120114588278569703107378314359221313018206559441857 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) * (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Int) = (331235049280784938840356367222973615875682429924252392595723522686583333423738656556259185039273607432178674371990380335803020632483931358829662781260083266988690625838227808783 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogK : Rat) * L2.lo)) = N3.frac (331235049280784938840356367222973615875682429924252392595723522686583333423738656556259185039273607432178674371990380335803020632483931358829662781260083266988690625838227808783) (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-146969303973078198399942607532999349081898508429871721208192121940110084658433783732739726923482689788568331037473540858756063376042277912 : Int) * 2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 + (66507501583943790772670592787281321279180894116104654958435053721972389183433492148030270467848786656055672585762630239382669932434274989309287019073 : Int) * 499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615) * (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) = (-264699601617829347791165840669260768245013565317543317897146362202491330879145751784721419783528475109383123746957246697241344418782722466384829571250055554755647 : Int) * 499034099903511222353254569420148753803661396682234795483118952876336938454452696716461427137875039366763896963796190614745256108908327615 * 2334512176811935331215843180159022043455266123301450500669089898607434035996039214992134379575521242967972735715572985036413476020982700906998935086537432367104 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) = N3.frac (-264699601617829347791165840669260768245013565317543317897146362202491330879145751784721419783528475109383123746957246697241344418782722466384829571250055554755647) (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (819024377023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-264699601617829347791165840669260768245013565317543317897146362202491330879145751784721419783528475109383123746957246697241344418782722466384829571250055554755647 : Int) * 819024377023 + (1 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) * (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) = (-264699601616731960200164559412005747427184649820049874669596726950885189734732756055856836555124656401208961736325585391993079031416469405081069964789394471087167 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 * 819024377023 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) / q11EdgeS000G037082F04LogDown)) = N3.frac (-264699601616731960200164559412005747427184649820049874669596726950885189734732756055856836555124656401208961736325585391993079031416469405081069964789394471087167) (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G037082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-264699601616731960200164559412005747427184649820049874669596726950885189734732756055856836555124656401208961736325585391993079031416469405081069964789394471087167 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040) * (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Int) = (331235049285773434077328291363965489414571755126109966354548050838517717118089598506665406887335929815587178681893905046223772937628611620890998009020139011870306983646331510257 : Int) * 898787188072595102518099624361223486730277457471058442757599610963862103858475097771971736136575678542669503250495599239019188268078339849194590008316911461335040 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) / q11EdgeS000G037082F04LogDown)) + ((q11EdgeS000G037082F04LogK : Rat) * L2.hi)) = N3.frac (331235049285773434077328291363965489414571755126109966354548050838517717118089598506665406887335929815587178681893905046223772937628611620890998009020139011870306983646331510257) (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248925846554 : Int) * 85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 ≤ (331235049280784938840356367222973615875682429924252392595723522686583333423738656556259185039273607432178674371990380335803020632483931358829662781260083266988690625838227808783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1566154659183007879411978391597282157112596607411888420584404784827632090604546524042158184762906594363720843308194311968304338584902442990951626301517782262022482105999556608 rfl
  have hInt115 : (331235049280784938840356367222973615875682429924252392595723522686583333423738656556259185039273607432178674371990380335803020632483931358829662781260083266988690625838227808783 : Int) * 1099511627776 < ((4248925846554 : Int)+1) * 85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84148871058799770909927051336455189645625350615398708308465240730982581366357571412280219605361574467826287630135370984111253868743735619409350307780218921737977517894000443391 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogK : Rat) * L2.lo))) = N3.frac (4248925846554) 1099511627776 := root129_rdn_cert (4248925846554 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248925846619 : Int)-1) * 85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 < (331235049285773434077328291363965489414571755126109966354548050838517717118089598506665406887335929815587178681893905046223772937628611620890998009020139011870306983646331510257 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 713026864108334834479477728382678586524676826673490449918350692130610535058247200589014893160667557739190417480412243008233195669019875842222252356550717798570733594510098431 rfl
  have hInt119 : (331235049285773434077328291363965489414571755126109966354548050838517717118089598506665406887335929815587178681893905046223772937628611620890998009020139011870306983646331510257 : Int) * 1099511627776 ≤ (4248925846619 : Int) * 85715025717982778789339029728052471802737947222810596729049645515810213456962117936322377790124481062190008473443565296079558207328638062400301934081736704000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85001998853874443954859551999669793216213270396137106279131294823679602921903870735733362896963813504450818055963153053071325011659618186558079681725185986201429266405489901568 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) / q11EdgeS000G037082F04LogDown)) + ((q11EdgeS000G037082F04LogK : Rat) * L2.hi))) = N3.frac (4248925846619) 1099511627776 := root129_rup_cert (4248925846619 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G037082F04LogPositive.lo = N3.frac (2124462923277) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G037082F04LogPositive.hi = N3.frac (4248925846619) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248925846554 : Int) * 549755813888 = (2124462923277 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogK : Rat) * L2.lo))) = q11EdgeS000G037082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248925846619 : Int) * 1099511627776 = (4248925846619 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G037082F04LogY * q11EdgeS000G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G037082F04LogY) * q11EdgeS000G037082F04LogP6) / ((1 : Rat) - (q11EdgeS000G037082F04LogY ^ 2))))) + ((q11EdgeS000G037082F04LogUp - q11EdgeS000G037082F04LogDown) / q11EdgeS000G037082F04LogDown)) + ((q11EdgeS000G037082F04LogK : Rat) * L2.hi))) = q11EdgeS000G037082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G037082F04LogValue : QI := ⟨((2124462923277 : Rat) / 549755813888), ((4248925846619 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G037082F04LogValue_exact : logI q11EdgeS000G037082F04LogArgument = q11EdgeS000G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS000G037082F04LogArgument q11EdgeS000G037082F04LogK q11EdgeS000G037082F04LogPositive q11EdgeS000G037082F04LogValue q11EdgeS000G037082F04LogK_exact q11EdgeS000G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04LogArgument = N3.frac (74613197212692868669595385828195377267553161) (1565087686611913347569921368137354025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565087686611913347569921368137354025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565087686611913347569921368137354024999999 rfl
  have hInt7 : (0 : Int) * 1565087686611913347569921368137354025000000 < (74613197212692868669595385828195377267553161 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74613197212692868669595385828195377267553160 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F04LogPositive.lo = N3.frac (2124462923277) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G037082F04LogPositive.hi = N3.frac (4248925846619) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G037082F04LogValue.lo = N3.frac (2124462923277) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G037082F04LogValue.hi = N3.frac (4248925846619) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2124462923277 : Int) * 549755813888 = (2124462923277 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G037082F04LogPositive.lo = q11EdgeS000G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248925846619 : Int) * 1099511627776 = (4248925846619 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G037082F04LogPositive.hi = q11EdgeS000G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G037082F04AtanMagnitude : Rat := ((8637500505117147784381 : Rat) / 82354336825000000000)
def q11EdgeS000G037082F04AtanReduced : Rat := ((82354336825000000000 : Rat) / 8637500505117147784381)
def q11EdgeS000G037082F04AtanRatio : Rat := ((82354336825000000000 : Rat) / 8637500505117147784381)
def q11EdgeS000G037082F04AtanDown : Rat := ((10483304849 : Rat) / 1099511627776)
def q11EdgeS000G037082F04AtanUp : Rat := ((5241652425 : Rat) / 549755813888)
def q11EdgeS000G037082F04AtanIndex : Nat := 0
theorem q11EdgeS000G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G037082F04AtanArgument = q11EdgeS000G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G037082F04AtanArgument = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (0 : Int) * 82354336825000000000 ≤ (8637500505117147784381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8637500505117147784381 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G037082F04AtanMagnitude = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8637500505117147784381 : Int) * 82354336825000000000 = (8637500505117147784381 : Int) * 82354336825000000000 := rfl
  have hBridge11 : q11EdgeS000G037082F04AtanArgument = q11EdgeS000G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G037082F04AtanMagnitude = q11EdgeS000G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS000G037082F04AtanMagnitude = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt5 : (1 : Int) * 82354336825000000000 < (8637500505117147784381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8555146168292147784380 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (82354336825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 82354336825000000000 * (8637500505117147784381 : Int) = (82354336825000000000 : Int) * 1 * (8637500505117147784381 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G037082F04AtanMagnitude) = N3.frac (82354336825000000000) (8637500505117147784381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G037082F04AtanReduced = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hInt14 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (82354336825000000000 : Int) * 8637500505117147784381 = (82354336825000000000 : Int) * 8637500505117147784381 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G037082F04AtanMagnitude) = q11EdgeS000G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G037082F04AtanIndex_exact : atIdx q11EdgeS000G037082F04AtanReduced = q11EdgeS000G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS000G037082F04AtanReduced = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8637500505117147784381 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8637500505117147784380 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (82354336825000000000 : Int) * 8 < (1 : Int) * 8637500505117147784381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7978665810517147784380 rfl
  have hBridge13 : q11EdgeS000G037082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G037082F04AtanIndex]
theorem q11EdgeS000G037082F04AtanRatio_exact : (q11EdgeS000G037082F04AtanReduced - (q11EdgeS000G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G037082F04AtanReduced * ((q11EdgeS000G037082F04AtanIndex : Rat) / 4)) = q11EdgeS000G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS000G037082F04AtanReduced = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G037082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G037082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G037082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((82354336825000000000 : Int) * 1 - (0 : Int) * 8637500505117147784381) * (8637500505117147784381 : Int) = (82354336825000000000 : Int) * 8637500505117147784381 * 1 := rfl
  have hBridge16 : (q11EdgeS000G037082F04AtanReduced - ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (82354336825000000000) (8637500505117147784381) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82354336825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8637500505117147784381 * 1 := rfl
  have hBridge22 : (q11EdgeS000G037082F04AtanReduced * ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G037082F04AtanReduced * ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (82354336825000000000 : Int) * 1 * (8637500505117147784381 : Int) = (82354336825000000000 : Int) * 8637500505117147784381 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F04AtanReduced - ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F04AtanReduced * ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (82354336825000000000) (8637500505117147784381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G037082F04AtanRatio = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hInt35 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8637500505117147784381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (82354336825000000000 : Int) * 8637500505117147784381 = (82354336825000000000 : Int) * 8637500505117147784381 := rfl
  have hBridge38 : ((q11EdgeS000G037082F04AtanReduced - ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G037082F04AtanReduced * ((q11EdgeS000G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G037082F04AtanDown_exact : rdn q11EdgeS000G037082F04AtanRatio = q11EdgeS000G037082F04AtanDown := by
  have hBridge1 : q11EdgeS000G037082F04AtanRatio = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hInt2 : 0 < (8637500505117147784381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (10483304849 : Int) * 8637500505117147784381 ≤ (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8334184970149056236531 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 < ((10483304849 : Int)+1) * 8637500505117147784381 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303315534968091547849 rfl
  have hBridge5 : (rdn q11EdgeS000G037082F04AtanRatio) = N3.frac (10483304849) 1099511627776 := root129_rdn_cert (10483304849 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10483304849 : Int) * 1099511627776 = (10483304849 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G037082F04AtanRatio) = q11EdgeS000G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G037082F04AtanUp_exact : rup q11EdgeS000G037082F04AtanRatio = q11EdgeS000G037082F04AtanUp := by
  have hBridge1 : q11EdgeS000G037082F04AtanRatio = N3.frac (82354336825000000000) (8637500505117147784381) := rfl
  have hInt2 : 0 < (8637500505117147784381 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((10483304850 : Int)-1) * 8637500505117147784381 < (82354336825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8334184970149056236530 rfl
  have hInt4 : (82354336825000000000 : Int) * 1099511627776 ≤ (10483304850 : Int) * 8637500505117147784381 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303315534968091547850 rfl
  have hBridge5 : (rup q11EdgeS000G037082F04AtanRatio) = N3.frac (10483304850) 1099511627776 := root129_rup_cert (10483304850 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G037082F04AtanUp = N3.frac (5241652425) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10483304850 : Int) * 549755813888 = (5241652425 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G037082F04AtanRatio) = q11EdgeS000G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G037082F04AtanH0 : Rat := ((8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G037082F04AtanH1 : Rat := ((2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G037082F04AtanH2 : Rat := ((1224345515323792758142128969201152256296519089644940689897368797213630333093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G037082F04AtanH3 : Rat := ((144678432593442346925152635376920485849639106446335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G037082F04AtanH4 : Rat := ((13297194918635907319552727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G037082F04AtanP1 : Rat := ((109899680557066912801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G037082F04AtanP2 : Rat := ((12077939786545351221159152697636937665601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G037082F04AtanP3 : Rat := ((1327361724328823034580187832290820787587056781000024764258401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G037082F04AtanP4 : Rat := ((145876629487415164219061038764096574306117388125209904601650256141655251298691201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G037082F04AtanP5 : Rat := ((16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G037082F04AtanP6 : Rat := ((1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G037082F04AtanH6_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 6 0 = q11EdgeS000G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G037082F04AtanH5_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 5 1 = q11EdgeS000G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-109899680557066912801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH6)) = q11EdgeS000G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 5 0 q11EdgeS000G037082F04AtanH6 q11EdgeS000G037082F04AtanH5 q11EdgeS000G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a608dffde313bb39 : q11EdgeS000G037082F04AtanH4 = N3.frac (13297194918635907319552727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanH4_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 4 2 = q11EdgeS000G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH4 = N3.frac (13297194918635907319552727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a608dffde313bb39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109899680557066912801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-109899680557066912801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH5) = N3.frac (-109899680557066912801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-109899680557066912801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297194918635907319552727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH5)) = N3.frac (13297194918635907319552727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297194918635907319552727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297194918635907319552727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH5)) = q11EdgeS000G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 4 1 q11EdgeS000G037082F04AtanH5 q11EdgeS000G037082F04AtanH4 q11EdgeS000G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4afabf0a9c7721ae : q11EdgeS000G037082F04AtanH3 = N3.frac (144678432593442346925152635376920485849639106446335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanH3_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 3 3 = q11EdgeS000G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH3 = N3.frac (144678432593442346925152635376920485849639106446335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4afabf0a9c7721ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH4 = N3.frac (13297194918635907319552727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a608dffde313bb39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109899680557066912801 : Int) * (13297194918635907319552727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1461357473863139573166151713076156614030758327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH4) = N3.frac (-1461357473863139573166151713076156614030758327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1461357473863139573166151713076156614030758327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144678432593442346925152635376920485849639106446335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH4)) = N3.frac (144678432593442346925152635376920485849639106446335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144678432593442346925152635376920485849639106446335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144678432593442346925152635376920485849639106446335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH4)) = q11EdgeS000G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 3 2 q11EdgeS000G037082F04AtanH4 q11EdgeS000G037082F04AtanH3 q11EdgeS000G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f7e17e6203e0874d : q11EdgeS000G037082F04AtanH2 = N3.frac (1224345515323792758142128969201152256296519089644940689897368797213630333093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanH2_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 2 4 = q11EdgeS000G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH2 = N3.frac (1224345515323792758142128969201152256296519089644940689897368797213630333093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7e17e6203e0874d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH3 = N3.frac (144678432593442346925152635376920485849639106446335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4afabf0a9c7721ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-109899680557066912801 : Int) * (144678432593442346925152635376920485849639106446335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-15900113525516451819239762738055034385450177972649616180860056431034335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH3) = N3.frac (-15900113525516451819239762738055034385450177972649616180860056431034335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-15900113525516451819239762738055034385450177972649616180860056431034335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224345515323792758142128969201152256296519089644940689897368797213630333093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH3)) = N3.frac (1224345515323792758142128969201152256296519089644940689897368797213630333093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224345515323792758142128969201152256296519089644940689897368797213630333093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224345515323792758142128969201152256296519089644940689897368797213630333093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH3)) = q11EdgeS000G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 2 3 q11EdgeS000G037082F04AtanH3 q11EdgeS000G037082F04AtanH2 q11EdgeS000G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a677f06b06e99011 : q11EdgeS000G037082F04AtanH1 = N3.frac (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanH1_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 1 5 = q11EdgeS000G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH1 = N3.frac (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a677f06b06e99011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH2 = N3.frac (1224345515323792758142128969201152256296519089644940689897368797213630333093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f7e17e6203e0874d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-109899680557066912801 : Int) * (1224345515323792758142128969201152256296519089644940689897368797213630333093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-134555181025562296929312037914493129848739731652927698349770141005637190641957770773766815623493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH2) = N3.frac (-134555181025562296929312037914493129848739731652927698349770141005637190641957770773766815623493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-134555181025562296929312037914493129848739731652927698349770141005637190641957770773766815623493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH2)) = N3.frac (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH2)) = q11EdgeS000G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 1 4 q11EdgeS000G037082F04AtanH2 q11EdgeS000G037082F04AtanH1 q11EdgeS000G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0731053c817b5119 : q11EdgeS000G037082F04AtanH0 = N3.frac (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanH0_exact : hsum (-q11EdgeS000G037082F04AtanDown ^ 2) 0 6 = q11EdgeS000G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge8 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (-109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G037082F04AtanH0 = N3.frac (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0731053c817b5119
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G037082F04AtanH1 = N3.frac (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a677f06b06e99011
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-109899680557066912801 : Int) * (2466930471307625582869320758587918199236274983590281021590483286893658146085997877505747443596121787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-271114870753202574863206726204790168364637864474652076462611988040392175795681747844152741287597124170417601380505295387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH1) = N3.frac (-271114870753202574863206726204790168364637864474652076462611988040392175795681747844152741287597124170417601380505295387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-271114870753202574863206726204790168364637864474652076462611988040392175795681747844152741287597124170417601380505295387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH1)) = N3.frac (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G037082F04AtanDown ^ 2)) * q11EdgeS000G037082F04AtanH1)) = q11EdgeS000G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G037082F04AtanDown ^ 2) 0 5 q11EdgeS000G037082F04AtanH1 q11EdgeS000G037082F04AtanH0 q11EdgeS000G037082F04AtanH1_exact hBridge33
theorem q11EdgeS000G037082F04AtanP0_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c7e491f52494124 : q11EdgeS000G037082F04AtanP1 = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP1_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP1 = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c7e491f52494124
  have hBridge2 : q11EdgeS000G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP0 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109899680557066912801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (109899680557066912801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP0 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 0 q11EdgeS000G037082F04AtanP0 q11EdgeS000G037082F04AtanP1 q11EdgeS000G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08e033b3c4d79bb3 : q11EdgeS000G037082F04AtanP2 = N3.frac (12077939786545351221159152697636937665601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP2_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP2 = N3.frac (12077939786545351221159152697636937665601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08e033b3c4d79bb3
  have hBridge2 : q11EdgeS000G037082F04AtanP1 = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6c7e491f52494124
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109899680557066912801 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12077939786545351221159152697636937665601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP1 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (12077939786545351221159152697636937665601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12077939786545351221159152697636937665601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12077939786545351221159152697636937665601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP1 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 1 q11EdgeS000G037082F04AtanP1 q11EdgeS000G037082F04AtanP2 q11EdgeS000G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e40e93f767c7c46f : q11EdgeS000G037082F04AtanP3 = N3.frac (1327361724328823034580187832290820787587056781000024764258401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP3_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP3 = N3.frac (1327361724328823034580187832290820787587056781000024764258401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e40e93f767c7c46f
  have hBridge2 : q11EdgeS000G037082F04AtanP2 = N3.frac (12077939786545351221159152697636937665601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08e033b3c4d79bb3
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12077939786545351221159152697636937665601 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1327361724328823034580187832290820787587056781000024764258401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP2 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (1327361724328823034580187832290820787587056781000024764258401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1327361724328823034580187832290820787587056781000024764258401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1327361724328823034580187832290820787587056781000024764258401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP2 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 2 q11EdgeS000G037082F04AtanP2 q11EdgeS000G037082F04AtanP3 q11EdgeS000G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0472ae409571cde0 : q11EdgeS000G037082F04AtanP4 = N3.frac (145876629487415164219061038764096574306117388125209904601650256141655251298691201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP4_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP4 = N3.frac (145876629487415164219061038764096574306117388125209904601650256141655251298691201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0472ae409571cde0
  have hBridge2 : q11EdgeS000G037082F04AtanP3 = N3.frac (1327361724328823034580187832290820787587056781000024764258401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e40e93f767c7c46f
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1327361724328823034580187832290820787587056781000024764258401 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (145876629487415164219061038764096574306117388125209904601650256141655251298691201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP3 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (145876629487415164219061038764096574306117388125209904601650256141655251298691201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145876629487415164219061038764096574306117388125209904601650256141655251298691201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (145876629487415164219061038764096574306117388125209904601650256141655251298691201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP3 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 3 q11EdgeS000G037082F04AtanP3 q11EdgeS000G037082F04AtanP4 q11EdgeS000G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_42fe84dbf8f80144 : q11EdgeS000G037082F04AtanP5 = N3.frac (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP5_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP5 = N3.frac (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42fe84dbf8f80144
  have hBridge2 : q11EdgeS000G037082F04AtanP4 = N3.frac (145876629487415164219061038764096574306117388125209904601650256141655251298691201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0472ae409571cde0
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145876629487415164219061038764096574306117388125209904601650256141655251298691201 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP4 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP4 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 4 q11EdgeS000G037082F04AtanP4 q11EdgeS000G037082F04AtanP5 q11EdgeS000G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_335d2146eb14e7f2 : q11EdgeS000G037082F04AtanP6 = N3.frac (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanP6_exact : (q11EdgeS000G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS000G037082F04AtanP6 = N3.frac (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_335d2146eb14e7f2
  have hBridge2 : q11EdgeS000G037082F04AtanP5 = N3.frac (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_42fe84dbf8f80144
  have hBridge3 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10483304849 : Int) * (10483304849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (109899680557066912801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G037082F04AtanDown ^ 2) = (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanDown) := pow_two q11EdgeS000G037082F04AtanDown
  have hBridge10 : (q11EdgeS000G037082F04AtanDown ^ 2) = N3.frac (109899680557066912801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16031794981408534213191946673546579948633990165925080580168069418434978666808527987727433272892964001 : Int) * (109899680557066912801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G037082F04AtanP5 * (q11EdgeS000G037082F04AtanDown ^ 2)) = N3.frac (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G037082F04AtanP5 * (q11EdgeS000G037082F04AtanDown ^ 2)) = q11EdgeS000G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G037082F04AtanDown ^ 2) 5 q11EdgeS000G037082F04AtanP5 q11EdgeS000G037082F04AtanP6 q11EdgeS000G037082F04AtanP5_exact hBridge19
def q11EdgeS000G037082F04AtanSeries : QI := ⟨((1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Rat) / (45045 * 2 ^ 520)), ((1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G037082F04AtanShifted : QI := ⟨((1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Rat) / (45045 * 2 ^ 520)), ((1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G037082F04AtanPositive : QI := ⟨((4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G037082F04AtanValue : QI := ⟨((1716625838979 : Rat) / 1099511627776), ((1716625838981 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_322da49877adc452 : q11EdgeS000G037082F04AtanSeries.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0dbae6868677dc7 : q11EdgeS000G037082F04AtanSeries.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanSeries_exact : atser q11EdgeS000G037082F04AtanRatio = q11EdgeS000G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G037082F04AtanRatio q11EdgeS000G037082F04AtanDown q11EdgeS000G037082F04AtanUp q11EdgeS000G037082F04AtanH0 q11EdgeS000G037082F04AtanP6 q11EdgeS000G037082F04AtanSeries
    q11EdgeS000G037082F04AtanDown_exact q11EdgeS000G037082F04AtanUp_exact q11EdgeS000G037082F04AtanH0_exact q11EdgeS000G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04AtanDown = N3.frac (10483304849) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G037082F04AtanUp = N3.frac (5241652425) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G037082F04AtanH0 = N3.frac (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0731053c817b5119
  have hBridge7 : q11EdgeS000G037082F04AtanP6 = N3.frac (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_335d2146eb14e7f2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (10483304849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10483304849 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G037082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10483304849 : Int) * (8947224712700385060582896724264231354384065934288784819881772058425303618112559057643876996374389988801234073284189559252453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (93796484215744578589775839995945432514672315817265333268584172626802696724056634596796926231251197989017032857644165761546413350044597 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) = N3.frac (93796484215744578589775839995945432514672315817265333268584172626802696724056634596796926231251197989017032857644165761546413350044597) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10483304849 : Int) * (1761889147213186396250664062697256902917306622015779318560763560355174672932916889993610337414815487147630494151499076801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) = N3.frac (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat)) = N3.frac (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((93796484215744578589775839995945432514672315817265333268584172626802696724056634596796926231251197989017032857644165761546413350044597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) - ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat))) = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((93796484215744578589775839995945432514672315817265333268584172626802696724056634596796926231251197989017032857644165761546413350044597 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (18470421040380471784555421987944193309351722756597829484781968333413906810999636684584014829237261320855051938198676412446946708049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1474108890247365359654141559340601145642767124959774255270917831390163225008174386225632173321895258628234313766657966445269020798887573560904713773671970693721 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) + ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat))) = N3.frac (1474108890247365359654141559340601145642767124959774255270917831390163225008174386225632173321895258628234313766657966445269020798887573560904713773671970693721) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5241652425 : Int) * 1099511627776 - (10483304849 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G037082F04AtanUp - q11EdgeS000G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1474108890247365359654141559340601145642767124959774255270917831390163225008174386225632173321895258628234313766657966445269020798887573560904713773671970693721 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) + ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F04AtanUp - q11EdgeS000G037082F04AtanDown)) = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G037082F04AtanSeries.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_322da49877adc452
  have hBridge52 : q11EdgeS000G037082F04AtanSeries.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0dbae6868677dc7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) - ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat))) = q11EdgeS000G037082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanH0) + ((q11EdgeS000G037082F04AtanDown * q11EdgeS000G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS000G037082F04AtanUp - q11EdgeS000G037082F04AtanDown)) = q11EdgeS000G037082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ad9a44e476642b1d : q11EdgeS000G037082F04AtanShifted.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_13bbc86b3a7e52a4 : q11EdgeS000G037082F04AtanShifted.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanShifted_exact : atanS q11EdgeS000G037082F04AtanReduced = q11EdgeS000G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G037082F04AtanReduced q11EdgeS000G037082F04AtanRatio q11EdgeS000G037082F04AtanIndex q11EdgeS000G037082F04AtanSeries q11EdgeS000G037082F04AtanShifted
    q11EdgeS000G037082F04AtanIndex_exact q11EdgeS000G037082F04AtanRatio_exact q11EdgeS000G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04AtanSeries.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_322da49877adc452
  have hBridge5 : q11EdgeS000G037082F04AtanSeries.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0dbae6868677dc7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G037082F04AtanSeries.lo) = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G037082F04AtanSeries.hi) = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G037082F04AtanShifted.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9a44e476642b1d
  have hBridge17 : q11EdgeS000G037082F04AtanShifted.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13bbc86b3a7e52a4
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G037082F04AtanSeries.lo) = q11EdgeS000G037082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G037082F04AtanSeries.hi) = q11EdgeS000G037082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G037082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_56d0e44bd45b8936 : q11EdgeS000G037082F04AtanPositive.lo = N3.frac (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3750fea075e03678 : q11EdgeS000G037082F04AtanPositive.hi = N3.frac (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G037082F04AtanPositive_exact : atanP q11EdgeS000G037082F04AtanMagnitude = q11EdgeS000G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G037082F04AtanMagnitude q11EdgeS000G037082F04AtanReduced q11EdgeS000G037082F04AtanShifted q11EdgeS000G037082F04AtanPositive
    q11EdgeS000G037082F04AtanReduced_exact q11EdgeS000G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04AtanMagnitude = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (1 : Int) * 82354336825000000000 < (8637500505117147784381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8555146168292147784380 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G037082F04AtanShifted.lo = N3.frac (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad9a44e476642b1d
  have hBridge24 : q11EdgeS000G037082F04AtanShifted.hi = N3.frac (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13bbc86b3a7e52a4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1474108890387984523103125429403185192858800301202219858607261456880613950254499256200768515680214447040729309607552370557632782127213027625378254585293811671641 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F04AtanShifted.hi) = N3.frac (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1474108890247365359654141431340583335806097657990699878817658197582724521785216056686591622763521058400752089599435199831048067273377641844077175516331283914151 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F04AtanShifted.lo) = N3.frac (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G037082F04AtanPositive.lo = N3.frac (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56d0e44bd45b8936
  have hBridge46 : q11EdgeS000G037082F04AtanPositive.hi = N3.frac (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3750fea075e03678
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G037082F04AtanShifted.hi) = q11EdgeS000G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G037082F04AtanShifted.lo) = q11EdgeS000G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G037082F04AtanValue_exact : atanI q11EdgeS000G037082F04AtanArgument = q11EdgeS000G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G037082F04AtanArgument q11EdgeS000G037082F04AtanMagnitude q11EdgeS000G037082F04AtanPositive q11EdgeS000G037082F04AtanValue
    q11EdgeS000G037082F04AtanMagnitude_exact q11EdgeS000G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04AtanArgument = N3.frac (8637500505117147784381) (82354336825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (82354336825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82354336824999999999 rfl
  have hInt7 : (0 : Int) * 82354336825000000000 ≤ (8637500505117147784381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8637500505117147784381 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G037082F04AtanPositive.lo = N3.frac (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56d0e44bd45b8936
  have hBridge10 : q11EdgeS000G037082F04AtanPositive.hi = N3.frac (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3750fea075e03678
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1716625838979 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2031900250258932781513858684283038388283522107238449131418586824263962436952813996076097563152561539330576023291413252460979639570395689380653263731659782080112748749737951232 rfl
  have hInt13 : (4604158199925116648966412164495901018731566793857815139103510493332863771446404990094307849626032950357135907847741998532969900439678714544498714322608711720091770781145999307 : Int) * 1099511627776 < ((1716625838979 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 917097348394701429181023913588945687948450712041747937426910369253844500228157310418240463023845515846657790439105615511224186851792461221090406773609056319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G037082F04AtanPositive.lo) = N3.frac (1716625838979) 1099511627776 := root129_rdn_cert (1716625838979 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1716625838981 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2031900266471221215884654668725005414512009001138353142516750516720180285511411588629826960188904569541952710622335257299237580434472052052817881702458713785878453218101428223 rfl
  have hInt17 : (4604158199927798746672673723497138127793401166320051035661687631509500990091209319314349293921097150392414780672260301866232639539570539722778714607615818850310915464238749749 : Int) * 1099511627776 ≤ (1716625838981 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 917097332182412994810227929146978661719963818141843926328746676797626651669559717864511065987502485635281103108183610672966245987716098548925788802810124614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G037082F04AtanPositive.hi) = N3.frac (1716625838981) 1099511627776 := root129_rup_cert (1716625838981 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G037082F04AtanValue.lo = N3.frac (1716625838979) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G037082F04AtanValue.hi = N3.frac (1716625838981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1716625838979 : Int) * 1099511627776 = (1716625838979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G037082F04AtanPositive.lo) = q11EdgeS000G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1716625838981 : Int) * 1099511627776 = (1716625838981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G037082F04AtanPositive.hi) = q11EdgeS000G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G037082F04 : EV := ⟨⟨((7189560209781 : Rat) / 1099511627776), ((3594780105003 : Rat) / 549755813888)⟩, ⟨((2124462923277 : Rat) / 1099511627776), ((4248925846619 : Rat) / 2199023255552)⟩, ⟨((1716625838979 : Rat) / 1099511627776), ((1716625838981 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G037082F04AtU_exact : edge q11EdgeS000G037082F04U q11EdgeS000G037082Y = q11EdgeS000G037082F04 := by
  refine q11Edge082_exact q11EdgeS000G037082F04U q11EdgeS000G037082Y q11EdgeS000G037082F04LogArgument q11EdgeS000G037082F04AtanArgument q11EdgeS000G037082F04LogValue q11EdgeS000G037082F04AtanValue q11EdgeS000G037082F04
    q11EdgeS000G037082F04LogArgument_exact q11EdgeS000G037082F04AtanArgument_exact q11EdgeS000G037082F04LogValue_exact q11EdgeS000G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G037082F04U = N3.frac (8637500505117147784381) (1251034646447456845000) := rfl
  have hBridge5 : q11EdgeS000G037082Y = N3.frac (16470867365000000) (250206929289491369) := rfl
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
  have hInt17 : 0 < (1251034646447456845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251034646447456844999 rfl
  have hInt18 : (0 : Int) * 1251034646447456845000 ≤ (8637500505117147784381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8637500505117147784381 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250206929289491369 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250206929289491368 rfl
  have hInt22 : (0 : Int) * 250206929289491369 ≤ (16470867365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16470867365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G037082F04LogValue.lo = N3.frac (2124462923277) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G037082F04LogValue.hi = N3.frac (4248925846619) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2124462923277 : Int) * (1099511627776 : Int) = (2124462923277 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) = N3.frac (2124462923277) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248925846619 : Int) * (2199023255552 : Int) = (4248925846619 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) = N3.frac (4248925846619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G037082F04AtanValue.lo = N3.frac (1716625838979) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G037082F04AtanValue.hi = N3.frac (1716625838981) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2124462923277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024951295501 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024951295501) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8637500505117147784381 : Int) * (1024951295501 : Int) * (1375527140519615931301463326720000 : Int) = (8853017332610362501371377763369881 : Int) * 1251034646447456845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (8853017332610362501371377763369881) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16470867365000000 : Int) * (1716625838979 : Int) * (4298522314123799785317072896 : Int) = (441786195455546187817734375 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.lo) = N3.frac (441786195455546187817734375) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1375527140519615931301463326720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((8853017332610362501371377763369881 : Int) * 4298522314123799785317072896 + (441786195455546187817734375 : Int) * 1375527140519615931301463326720000) * (1375527140519615931301463326720000 : Int) = (8994388915156137281473052763369881 : Int) * 1375527140519615931301463326720000 * 4298522314123799785317072896 := rfl
  have hBridge57 : ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.lo)) = N3.frac (8994388915156137281473052763369881) (1375527140519615931301463326720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248925846619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049902591067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049902591067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251034646447456845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8637500505117147784381 : Int) * (2049902591067 : Int) * (2751054281039231862602926653440000 : Int) = (17706034665782162535575370132724527 : Int) * 1251034646447456845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (17706034665782162535575370132724527) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250206929289491369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (16470867365000000 : Int) * (1716625838981 : Int) * (4298522314123799785317072896 : Int) = (441786195456060902422890625 : Int) * 250206929289491369 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.hi) = N3.frac (441786195456060902422890625) (4298522314123799785317072896) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4298522314123799785317072896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751054281039231862602926653440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((17706034665782162535575370132724527 : Int) * 4298522314123799785317072896 + (441786195456060902422890625 : Int) * 2751054281039231862602926653440000) * (2751054281039231862602926653440000 : Int) = (17988777830874041513126020132724527 : Int) * 2751054281039231862602926653440000 * 4298522314123799785317072896 := rfl
  have hBridge77 : ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.hi)) = N3.frac (17988777830874041513126020132724527) (2751054281039231862602926653440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1375527140519615931301463326720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7189560209781 : Int) * 1375527140519615931301463326720000 ≤ (8994388915156137281473052763369881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66279155657371327431462833094656 rfl
  have hInt80 : (8994388915156137281473052763369881 : Int) * 1099511627776 < ((7189560209781 : Int)+1) * 1375527140519615931301463326720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309247984862244603870000493625343 rfl
  have hBridge81 : (rdn ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.lo))) = N3.frac (7189560209781) 1099511627776 := root129_rdn_cert (7189560209781 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751054281039231862602926653440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7189560210006 : Int)-1) * 2751054281039231862602926653440000 < (17988777830874041513126020132724527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565693181603809918793991902461951 rfl
  have hInt84 : (17988777830874041513126020132724527 : Int) * 1099511627776 ≤ (7189560210006 : Int) * 2751054281039231862602926653440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185361099435421943808934750978048 rfl
  have hBridge85 : (rup ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.hi))) = N3.frac (7189560210006) 1099511627776 := root129_rup_cert (7189560210006 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G037082F04.g.lo = N3.frac (7189560209781) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7189560209781 : Int) * 1099511627776 = (7189560209781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.lo))) = q11EdgeS000G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G037082F04.g.hi = N3.frac (3594780105003) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7189560210006 : Int) * 549755813888 = (3594780105003 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G037082Y * q11EdgeS000G037082F04AtanValue.hi))) = q11EdgeS000G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G037082F04.l.lo = N3.frac (2124462923277) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2124462923277 : Int) * 1099511627776 = (2124462923277 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.lo) = q11EdgeS000G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G037082F04.l.hi = N3.frac (4248925846619) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248925846619 : Int) * 2199023255552 = (4248925846619 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G037082F04LogValue.hi) = q11EdgeS000G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G037082F04.a.lo = N3.frac (1716625838979) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1716625838979 : Int) * 1099511627776 = (1716625838979 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G037082F04AtanValue.lo = q11EdgeS000G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G037082F04.a.hi = N3.frac (1716625838981) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1716625838981 : Int) * 1099511627776 = (1716625838981 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G037082F04AtanValue.hi = q11EdgeS000G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G037082F04_exact : edge (q11EdgeS000G037082X + frequencyEdge 4) q11EdgeS000G037082Y = q11EdgeS000G037082F04 := by
  rw [q11EdgeS000G037082F04U_exact]
  exact q11EdgeS000G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
