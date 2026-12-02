/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G031.Coordinates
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
def q11EdgeS002G031082P05U : Rat := ((6095461662501430997 : Rat) / 4029397519994702500)
def q11EdgeS002G031082P05LogArgument : Rat := ((37771307017441586601955307072752414009 : Rat) / 16236044374139458933275628063506250000)
def q11EdgeS002G031082P05AtanArgument : Rat := ((6095461662501430997 : Rat) / 785273289000000000)
theorem q11EdgeS002G031082P05U_exact : q11EdgeS002G031082X - pinnedEdge 5 = q11EdgeS002G031082P05U := by
  have hBridge1 : q11EdgeS002G031082X = N3.frac (19242368984993591369) (8058795039989405000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8058795039989405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19242368984993591369 : Int) * 32 - (28 : Int) * 8058795039989405000) * (4029397519994702500 : Int) = (6095461662501430997 : Int) * 8058795039989405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G031082X - pinnedEdge 5) = N3.frac (6095461662501430997) (4029397519994702500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G031082P05U = N3.frac (6095461662501430997) (4029397519994702500) := rfl
  have hInt9 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6095461662501430997 : Int) * 4029397519994702500 = (6095461662501430997 : Int) * 4029397519994702500 := rfl
  have hBridge12 : (q11EdgeS002G031082X - pinnedEdge 5) = q11EdgeS002G031082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G031082P05LogArgument_exact : q11EdgeS002G031082P05U ^ 2 + q11EdgeS002G031082Y ^ 2 = q11EdgeS002G031082P05LogArgument := by
  have hBridge1 : q11EdgeS002G031082P05U = N3.frac (6095461662501430997) (4029397519994702500) := rfl
  have hInt2 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6095461662501430997 : Int) * (6095461662501430997 : Int) * (16236044374139458933275628063506250000 : Int) = (37154652879024709080955307072752414009 : Int) * 4029397519994702500 * 4029397519994702500 := rfl
  have hBridge6 : (q11EdgeS002G031082P05U * q11EdgeS002G031082P05U) = N3.frac (37154652879024709080955307072752414009) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05U ^ 2) = (q11EdgeS002G031082P05U * q11EdgeS002G031082P05U) := pow_two q11EdgeS002G031082P05U
  have hBridge8 : (q11EdgeS002G031082P05U ^ 2) = N3.frac (37154652879024709080955307072752414009) (16236044374139458933275628063506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt10 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (314109315600000 : Int) * (314109315600000 : Int) * (2597767099862313429324100490161 : Int) = (98664662146700403360000000000 : Int) * 1611759007997881 * 1611759007997881 := rfl
  have hBridge14 : (q11EdgeS002G031082Y * q11EdgeS002G031082Y) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G031082Y ^ 2) = (q11EdgeS002G031082Y * q11EdgeS002G031082Y) := pow_two q11EdgeS002G031082Y
  have hBridge16 : (q11EdgeS002G031082Y ^ 2) = N3.frac (98664662146700403360000000000) (2597767099862313429324100490161) := hBridge15.trans hBridge14
  have hInt17 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2597767099862313429324100490161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37154652879024709080955307072752414009 : Int) * 2597767099862313429324100490161 + (98664662146700403360000000000 : Int) * 16236044374139458933275628063506250000) * (16236044374139458933275628063506250000 : Int) = (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 * 2597767099862313429324100490161 := rfl
  have hBridge21 : ((q11EdgeS002G031082P05U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G031082P05LogArgument = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := rfl
  have hInt23 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 = (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 := rfl
  have hBridge26 : ((q11EdgeS002G031082P05U ^ 2) + (q11EdgeS002G031082Y ^ 2)) = q11EdgeS002G031082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G031082P05AtanArgument_exact : q11EdgeS002G031082P05U / q11EdgeS002G031082Y = q11EdgeS002G031082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G031082P05U = N3.frac (6095461662501430997) (4029397519994702500) := rfl
  have hBridge2 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
  have hInt3 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (314109315600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6095461662501430997 : Int) * 1611759007997881 * (785273289000000000 : Int) = (6095461662501430997 : Int) * 4029397519994702500 * (314109315600000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G031082P05U / q11EdgeS002G031082Y) = N3.frac (6095461662501430997) (785273289000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G031082P05AtanArgument = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hInt10 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6095461662501430997 : Int) * 785273289000000000 = (6095461662501430997 : Int) * 785273289000000000 := rfl
  have hBridge13 : (q11EdgeS002G031082P05U / q11EdgeS002G031082Y) = q11EdgeS002G031082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G031082P05LogK : Int := 1
def q11EdgeS002G031082P05LogDown : Rat := ((1278944252213 : Rat) / 1099511627776)
def q11EdgeS002G031082P05LogUp : Rat := ((639472126107 : Rat) / 549755813888)
def q11EdgeS002G031082P05LogY : Rat := ((179432624437 : Rat) / 2378455879989)
theorem q11EdgeS002G031082P05LogK_exact : logRed q11EdgeS002G031082P05LogArgument = q11EdgeS002G031082P05LogK := by
  have hBridge1 : q11EdgeS002G031082P05LogArgument = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := rfl
  have hInt2 : (16236044374139458933275628063506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4843343153625369125686554176063244889 : Int) * 37771307017441586601955307072752414009 + (-11267485911641806758567614411950118877 : Int) * 16236044374139458933275628063506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G031082P05LogArgument.num = (37771307017441586601955307072752414009 : Int) ∧ q11EdgeS002G031082P05LogArgument.den = (16236044374139458933275628063506250000 : Nat) := N3.canonical hInt2 (4843343153625369125686554176063244889) (-11267485911641806758567614411950118877) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 124 ≤ 37771307017441586601955307072752414009 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37771307017441586601955307072752414009 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37771307017441586601955307072752414009 = 124 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 123 ≤ 16236044374139458933275628063506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (16236044374139458933275628063506250000 : Nat) < 2 ^ (123 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 16236044374139458933275628063506250000 = 123 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (32472088748278917866551256127012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37771307017441586601955307072752414009 : Int) * 1 * (32472088748278917866551256127012500000 : Int) = (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G031082P05LogArgument / pow2z (1 : Int)) = N3.frac (37771307017441586601955307072752414009) (32472088748278917866551256127012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (32472088748278917866551256127012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32472088748278917866551256127012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (37771307017441586601955307072752414009 : Int) * 3 ≤ (4 : Int) * 32472088748278917866551256127012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16574433940790911660339103289792757973 rfl
  have hBridge42 : (q11EdgeS002G031082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (32472088748278917866551256127012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32472088748278917866551256127012499999 rfl
  have hInt45 : (2 : Int) * 32472088748278917866551256127012500000 ≤ (37771307017441586601955307072752414009 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48369743555766924072763408964232242027 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G031082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (124 : Int) - 123 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G031082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G031082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37771307017441586601955307072752414009 : Int) - (Nat.log2 16236044374139458933275628063506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G031082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G031082P05LogDown_exact : rdn (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK) = q11EdgeS002G031082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogArgument = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := rfl
  have hInt10 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32472088748278917866551256127012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37771307017441586601955307072752414009 : Int) * 1 * (32472088748278917866551256127012500000 : Int) = (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK) = N3.frac (37771307017441586601955307072752414009) (32472088748278917866551256127012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32472088748278917866551256127012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1278944252213 : Int) * 32472088748278917866551256127012500000 ≤ (37771307017441586601955307072752414009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12498706122710671366096021465393413984 rfl
  have hInt18 : (37771307017441586601955307072752414009 : Int) * 1099511627776 < ((1278944252213 : Int)+1) * 32472088748278917866551256127012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19973382625568246500455234661619086015 rfl
  have hBridge19 : (rdn (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK)) = N3.frac (1278944252213) 1099511627776 := root129_rdn_cert (1278944252213 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P05LogDown = N3.frac (1278944252213) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278944252213 : Int) * 1099511627776 = (1278944252213 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK)) = q11EdgeS002G031082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P05LogUp_exact : rup (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK) = q11EdgeS002G031082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G031082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G031082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G031082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogArgument = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := rfl
  have hInt10 : (16236044374139458933275628063506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32472088748278917866551256127012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37771307017441586601955307072752414009 : Int) * 1 * (32472088748278917866551256127012500000 : Int) = (37771307017441586601955307072752414009 : Int) * 16236044374139458933275628063506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK) = N3.frac (37771307017441586601955307072752414009) (32472088748278917866551256127012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (32472088748278917866551256127012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1278944252214 : Int)-1) * 32472088748278917866551256127012500000 < (37771307017441586601955307072752414009 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12498706122710671366096021465393413983 rfl
  have hInt18 : (37771307017441586601955307072752414009 : Int) * 1099511627776 ≤ (1278944252214 : Int) * 32472088748278917866551256127012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19973382625568246500455234661619086016 rfl
  have hBridge19 : (rup (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK)) = N3.frac (1278944252214) 1099511627776 := root129_rup_cert (1278944252214 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G031082P05LogUp = N3.frac (639472126107) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1278944252214 : Int) * 549755813888 = (639472126107 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G031082P05LogArgument / pow2z q11EdgeS002G031082P05LogK)) = q11EdgeS002G031082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G031082P05LogY_exact : logCoordinate q11EdgeS002G031082P05LogDown = q11EdgeS002G031082P05LogY := by
  have hBridge1 : q11EdgeS002G031082P05LogDown = N3.frac (1278944252213) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1278944252213 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (179432624437 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G031082P05LogDown - (1 : Rat)) = N3.frac (179432624437) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1278944252213 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2378455879989 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G031082P05LogDown + (1 : Rat)) = N3.frac (2378455879989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179432624437 : Int) * 1099511627776 * (2378455879989 : Int) = (179432624437 : Int) * 1099511627776 * (2378455879989 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G031082P05LogDown - (1 : Rat)) / (q11EdgeS002G031082P05LogDown + (1 : Rat))) = N3.frac (179432624437) (2378455879989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G031082P05LogDown = ((q11EdgeS002G031082P05LogDown - (1 : Rat)) / (q11EdgeS002G031082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G031082P05LogDown = N3.frac (179432624437) (2378455879989) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt23 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (179432624437 : Int) * 2378455879989 = (179432624437 : Int) * 2378455879989 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G031082P05LogDown = q11EdgeS002G031082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G031082P05LogH0 : Rat := ((9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772 : Rat) / 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335)
def q11EdgeS002G031082P05LogH1 : Rat := ((570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373 : Rat) / 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135)
def q11EdgeS002G031082P05LogH2 : Rat := ((60592530373122134946324966899742641484408205392189912286470365873193809312 : Rat) / 301730594186413112047898279493272700743927311766488153420662301114037485935)
def q11EdgeS002G031082P05LogH3 : Rat := ((1530693410726448303794442458857201751409199177825 : Rat) / 10667413850492900958908367649943791314038431631547)
def q11EdgeS002G031082P05LogH4 : Rat := ((210496096646491169976916 : Rat) / 1885684124351416123546707)
def q11EdgeS002G031082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P05LogP1 : Rat := ((32196066712349489566969 : Rat) / 5657052373054248370640121)
def q11EdgeS002G031082P05LogP2 : Rat := ((1036586711746058869770685974229276179135846961 : Rat) / 32002241551478702876725102949831373942115294894641)
def q11EdgeS002G031082P05LogP3 : Rat := ((33374014924511101615230275508577027252393662892346956259024944631209 : Rat) / 181038356511847867228738967695963620446356387059892892052397380668422491561)
def q11EdgeS002G031082P05LogP4 : Rat := ((1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521 : Rat) / 1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881)
def q11EdgeS002G031082P05LogP5 : Rat := ((34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849 : Rat) / 5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601)
def q11EdgeS002G031082P05LogP6 : Rat := ((1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681 : Rat) / 32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721)
theorem q11EdgeS002G031082P05LogH6_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 6 0 = q11EdgeS002G031082P05LogH6 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G031082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G031082P05LogH5_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 5 1 = q11EdgeS002G031082P05LogH5 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5657052373054248370640121 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH6)) = q11EdgeS002G031082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 5 0 q11EdgeS002G031082P05LogH6 q11EdgeS002G031082P05LogH5 q11EdgeS002G031082P05LogH6_exact hBridge32
theorem q11EdgeS002G031082P05LogH4_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 4 2 = q11EdgeS002G031082P05LogH4 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH4 = N3.frac (210496096646491169976916) (1885684124351416123546707) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (1 : Int) * (5657052373054248370640121 : Int) = (2926915155668135415179 : Int) * 5657052373054248370640121 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH5) = N3.frac (2926915155668135415179) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1885684124351416123546707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5657052373054248370640121 + (2926915155668135415179 : Int) * 9) * (1885684124351416123546707 : Int) = (210496096646491169976916 : Int) * 9 * 5657052373054248370640121 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH5)) = N3.frac (210496096646491169976916) (1885684124351416123546707) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1885684124351416123546707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1885684124351416123546707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210496096646491169976916 : Int) * 1885684124351416123546707 = (210496096646491169976916 : Int) * 1885684124351416123546707 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH5)) = q11EdgeS002G031082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 4 1 q11EdgeS002G031082P05LogH5 q11EdgeS002G031082P05LogH4 q11EdgeS002G031082P05LogH5_exact hBridge32
theorem q11EdgeS002G031082P05LogH3_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 3 3 = q11EdgeS002G031082P05LogH3 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH3 = N3.frac (1530693410726448303794442458857201751409199177825) (10667413850492900958908367649943791314038431631547) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH4 = N3.frac (210496096646491169976916) (1885684124351416123546707) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1885684124351416123546707 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (210496096646491169976916 : Int) * (10667413850492900958908367649943791314038431631547 : Int) = (6777146370319595378961366008088706546566087604 : Int) * 5657052373054248370640121 * 1885684124351416123546707 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH4) = N3.frac (6777146370319595378961366008088706546566087604) (10667413850492900958908367649943791314038431631547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10667413850492900958908367649943791314038431631547 + (6777146370319595378961366008088706546566087604 : Int) * 7) * (10667413850492900958908367649943791314038431631547 : Int) = (1530693410726448303794442458857201751409199177825 : Int) * 7 * 10667413850492900958908367649943791314038431631547 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH4)) = N3.frac (1530693410726448303794442458857201751409199177825) (10667413850492900958908367649943791314038431631547) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1530693410726448303794442458857201751409199177825 : Int) * 10667413850492900958908367649943791314038431631547 = (1530693410726448303794442458857201751409199177825 : Int) * 10667413850492900958908367649943791314038431631547 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH4)) = q11EdgeS002G031082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 3 2 q11EdgeS002G031082P05LogH4 q11EdgeS002G031082P05LogH3 q11EdgeS002G031082P05LogH4_exact hBridge32
theorem q11EdgeS002G031082P05LogH2_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 2 4 = q11EdgeS002G031082P05LogH2 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH2 = N3.frac (60592530373122134946324966899742641484408205392189912286470365873193809312) (301730594186413112047898279493272700743927311766488153420662301114037485935) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH3 = N3.frac (1530693410726448303794442458857201751409199177825) (10667413850492900958908367649943791314038431631547) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10667413850492900958908367649943791314038431631547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60346118837282622409579655898654540148785462353297630684132460222807497187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (1530693410726448303794442458857201751409199177825 : Int) * (60346118837282622409579655898654540148785462353297630684132460222807497187 : Int) = (49282307167902507349062200217620267124548607778456320467581130077262425 : Int) * 5657052373054248370640121 * 10667413850492900958908367649943791314038431631547 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH3) = N3.frac (49282307167902507349062200217620267124548607778456320467581130077262425) (60346118837282622409579655898654540148785462353297630684132460222807497187) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60346118837282622409579655898654540148785462353297630684132460222807497187 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301730594186413112047898279493272700743927311766488153420662301114037485935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60346118837282622409579655898654540148785462353297630684132460222807497187 + (49282307167902507349062200217620267124548607778456320467581130077262425 : Int) * 5) * (301730594186413112047898279493272700743927311766488153420662301114037485935 : Int) = (60592530373122134946324966899742641484408205392189912286470365873193809312 : Int) * 5 * 60346118837282622409579655898654540148785462353297630684132460222807497187 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH3)) = N3.frac (60592530373122134946324966899742641484408205392189912286470365873193809312) (301730594186413112047898279493272700743927311766488153420662301114037485935) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301730594186413112047898279493272700743927311766488153420662301114037485935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301730594186413112047898279493272700743927311766488153420662301114037485935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60592530373122134946324966899742641484408205392189912286470365873193809312 : Int) * 301730594186413112047898279493272700743927311766488153420662301114037485935 = (60592530373122134946324966899742641484408205392189912286470365873193809312 : Int) * 301730594186413112047898279493272700743927311766488153420662301114037485935 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH3)) = q11EdgeS002G031082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 2 3 q11EdgeS002G031082P05LogH3 q11EdgeS002G031082P05LogH2 q11EdgeS002G031082P05LogH3_exact hBridge32
theorem q11EdgeS002G031082P05LogH1_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 1 5 = q11EdgeS002G031082P05LogH1 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH1 = N3.frac (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373) (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH2 = N3.frac (60592530373122134946324966899742641484408205392189912286470365873193809312) (301730594186413112047898279493272700743927311766488153420662301114037485935) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301730594186413112047898279493272700743927311766488153420662301114037485935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (60592530373122134946324966899742641484408205392189912286470365873193809312 : Int) * (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) = (1950841150163102965657403608474245795602849602857074578816375217924004637961032322125462439815328 : Int) * 5657052373054248370640121 * 301730594186413112047898279493272700743927311766488153420662301114037485935 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH2) = N3.frac (1950841150163102965657403608474245795602849602857074578816375217924004637961032322125462439815328) (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 + (1950841150163102965657403608474245795602849602857074578816375217924004637961032322125462439815328 : Int) * 3) * (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) = (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373 : Int) * 3 * 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH2)) = N3.frac (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373) (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373 : Int) * 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 = (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373 : Int) * 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH2)) = q11EdgeS002G031082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 1 4 q11EdgeS002G031082P05LogH2 q11EdgeS002G031082P05LogH1 q11EdgeS002G031082P05LogH2_exact hBridge32
theorem q11EdgeS002G031082P05LogH0_exact : hsum (q11EdgeS002G031082P05LogY ^ 2) 0 6 = q11EdgeS002G031082P05LogH0 := by
  have hBridge1 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt2 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge6 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge8 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G031082P05LogH0 = N3.frac (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772) (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G031082P05LogH1 = N3.frac (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373) (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135) := rfl
  have hInt19 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32196066712349489566969 : Int) * (570919432438602000624246179883961699317296192575020970818637387028411778248367487101222284267881373 : Int) * (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) = (18381360134169937241332049917133088155162251324571557470550811077841608617718183409882593367427921633209550458244831168437 : Int) * 5657052373054248370640121 * 1706905773865316692975766328826462360565080028916491688719463035431463320831219364337290465484198135 := rfl
  have hBridge23 : ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH1) = N3.frac (18381360134169937241332049917133088155162251324571557470550811077841608617718183409882593367427921633209550458244831168437) (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 + (18381360134169937241332049917133088155162251324571557470550811077841608617718183409882593367427921633209550458244831168437 : Int) * 1) * (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) = (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772 : Int) * 1 * 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH1)) = N3.frac (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772) (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772 : Int) * 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 = (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772 : Int) * 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G031082P05LogY ^ 2) * q11EdgeS002G031082P05LogH1)) = q11EdgeS002G031082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 0 5 q11EdgeS002G031082P05LogH1 q11EdgeS002G031082P05LogH0 q11EdgeS002G031082P05LogH1_exact hBridge32
theorem q11EdgeS002G031082P05LogP0_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P05LogP0 := by
  have hBridge1 : q11EdgeS002G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G031082P05LogP1_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P05LogP1 := by
  have hBridge1 : q11EdgeS002G031082P05LogP1 = N3.frac (32196066712349489566969) (5657052373054248370640121) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32196066712349489566969 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 1 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP0 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32196066712349489566969 : Int) * 5657052373054248370640121 = (32196066712349489566969 : Int) * 5657052373054248370640121 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP0 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 0 q11EdgeS002G031082P05LogP0 q11EdgeS002G031082P05LogP1 q11EdgeS002G031082P05LogP0_exact hBridge19
theorem q11EdgeS002G031082P05LogP2_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P05LogP2 := by
  have hBridge1 : q11EdgeS002G031082P05LogP2 = N3.frac (1036586711746058869770685974229276179135846961) (32002241551478702876725102949831373942115294894641) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP1 = N3.frac (32196066712349489566969) (5657052373054248370640121) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32002241551478702876725102949831373942115294894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32196066712349489566969 : Int) * (32196066712349489566969 : Int) * (32002241551478702876725102949831373942115294894641 : Int) = (1036586711746058869770685974229276179135846961 : Int) * 5657052373054248370640121 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP1 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (1036586711746058869770685974229276179135846961) (32002241551478702876725102949831373942115294894641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32002241551478702876725102949831373942115294894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32002241551478702876725102949831373942115294894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1036586711746058869770685974229276179135846961 : Int) * 32002241551478702876725102949831373942115294894641 = (1036586711746058869770685974229276179135846961 : Int) * 32002241551478702876725102949831373942115294894641 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP1 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 1 q11EdgeS002G031082P05LogP1 q11EdgeS002G031082P05LogP2 q11EdgeS002G031082P05LogP1_exact hBridge19
theorem q11EdgeS002G031082P05LogP3_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P05LogP3 := by
  have hBridge1 : q11EdgeS002G031082P05LogP3 = N3.frac (33374014924511101615230275508577027252393662892346956259024944631209) (181038356511847867228738967695963620446356387059892892052397380668422491561) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP2 = N3.frac (1036586711746058869770685974229276179135846961) (32002241551478702876725102949831373942115294894641) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (32002241551478702876725102949831373942115294894641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (181038356511847867228738967695963620446356387059892892052397380668422491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1036586711746058869770685974229276179135846961 : Int) * (32196066712349489566969 : Int) * (181038356511847867228738967695963620446356387059892892052397380668422491561 : Int) = (33374014924511101615230275508577027252393662892346956259024944631209 : Int) * 32002241551478702876725102949831373942115294894641 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP2 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (33374014924511101615230275508577027252393662892346956259024944631209) (181038356511847867228738967695963620446356387059892892052397380668422491561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (181038356511847867228738967695963620446356387059892892052397380668422491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (181038356511847867228738967695963620446356387059892892052397380668422491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33374014924511101615230275508577027252393662892346956259024944631209 : Int) * 181038356511847867228738967695963620446356387059892892052397380668422491561 = (33374014924511101615230275508577027252393662892346956259024944631209 : Int) * 181038356511847867228738967695963620446356387059892892052397380668422491561 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP2 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 2 q11EdgeS002G031082P05LogP2 q11EdgeS002G031082P05LogP3 q11EdgeS002G031082P05LogP2_exact hBridge19
theorem q11EdgeS002G031082P05LogP4_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P05LogP4 := by
  have hBridge1 : q11EdgeS002G031082P05LogP4 = N3.frac (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521) (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP3 = N3.frac (33374014924511101615230275508577027252393662892346956259024944631209) (181038356511847867228738967695963620446356387059892892052397380668422491561) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (181038356511847867228738967695963620446356387059892892052397380668422491561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33374014924511101615230275508577027252393662892346956259024944631209 : Int) * (32196066712349489566969 : Int) * (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 : Int) = (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521 : Int) * 181038356511847867228738967695963620446356387059892892052397380668422491561 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP3 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521) (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521 : Int) * 1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 = (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521 : Int) * 1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP3 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 3 q11EdgeS002G031082P05LogP3 q11EdgeS002G031082P05LogP4 q11EdgeS002G031082P05LogP3_exact hBridge19
theorem q11EdgeS002G031082P05LogP5_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P05LogP5 := by
  have hBridge1 : q11EdgeS002G031082P05LogP5 = N3.frac (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849) (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP4 = N3.frac (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521) (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1074512010968506941612549233643825683051419583667861851078679171225583013312138434812935521 : Int) * (32196066712349489566969 : Int) * (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 : Int) = (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849 : Int) * 1024143464319190015785459797295877416339048017349895013231677821258877992498731618602374279290518881 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP4 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849) (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849 : Int) * 5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 = (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849 : Int) * 5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP4 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 4 q11EdgeS002G031082P05LogP4 q11EdgeS002G031082P05LogP5 q11EdgeS002G031082P05LogP4_exact hBridge19
theorem q11EdgeS002G031082P05LogP6_exact : (q11EdgeS002G031082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P05LogP6 := by
  have hBridge1 : q11EdgeS002G031082P05LogP6 = N3.frac (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681) (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721) := rfl
  have hBridge2 : q11EdgeS002G031082P05LogP5 = N3.frac (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849) (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601) := rfl
  have hBridge3 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hInt4 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge8 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge10 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge9.trans hBridge8
  have hInt11 : (5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34595060388362855960609096852101726936664846086023907080585771060679343846791701938953556698684631221754008405849 : Int) * (32196066712349489566969 : Int) * (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 : Int) = (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681 : Int) * 5793633215174872822478087761788842017016356627571207825820460697576984694715746220248675016907515657375160444782200206624601 * 5657052373054248370640121 := rfl
  have hBridge15 : (q11EdgeS002G031082P05LogP5 * (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681) (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681 : Int) * 32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 = (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681 : Int) * 32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 := rfl
  have hBridge19 : (q11EdgeS002G031082P05LogP5 * (q11EdgeS002G031082P05LogY ^ 2)) = q11EdgeS002G031082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05LogY ^ 2) 5 q11EdgeS002G031082P05LogP5 q11EdgeS002G031082P05LogP6 q11EdgeS002G031082P05LogP5_exact hBridge19
def q11EdgeS002G031082P05LogPositive : QI := ⟨((116041908639 : Rat) / 137438953472), ((464167634557 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P05LogPositive_exact : logPos q11EdgeS002G031082P05LogArgument q11EdgeS002G031082P05LogK = q11EdgeS002G031082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G031082P05LogArgument q11EdgeS002G031082P05LogK q11EdgeS002G031082P05LogDown q11EdgeS002G031082P05LogUp q11EdgeS002G031082P05LogY q11EdgeS002G031082P05LogH0 q11EdgeS002G031082P05LogP6 q11EdgeS002G031082P05LogPositive
    q11EdgeS002G031082P05LogDown_exact q11EdgeS002G031082P05LogUp_exact q11EdgeS002G031082P05LogY_exact q11EdgeS002G031082P05LogH0_exact q11EdgeS002G031082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05LogDown = N3.frac (1278944252213) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P05LogUp = N3.frac (639472126107) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082P05LogY = N3.frac (179432624437) (2378455879989) := rfl
  have hBridge7 : q11EdgeS002G031082P05LogH0 = N3.frac (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772) (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335) := rfl
  have hBridge8 : q11EdgeS002G031082P05LogP6 = N3.frac (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681) (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1278944252213 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1278944252212 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G031082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2378455879989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2378455879988 rfl
  have hInt15 : (0 : Int) * 2378455879989 ≤ (179432624437 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179432624437 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G031082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (179432624437 : Int) * (9674436718758957974704811652898536449849089963943251267171318640372816099810628550491007621546620683925143625095245175542772 : Int) * (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) = (1735909570396598699004674615251364293272727044826455276203075564936072976901387619521162662502679418265236379102999855937602345905919364 : Int) * 2378455879989 * 9656055358624788037463479602981403361693927712618679709700767829294974491192910367081125028179192762291934074637000344374335 := rfl
  have hBridge21 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0) = N3.frac (1735909570396598699004674615251364293272727044826455276203075564936072976901387619521162662502679418265236379102999855937602345905919364) (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1735909570396598699004674615251364293272727044826455276203075564936072976901387619521162662502679418265236379102999855937602345905919364 : Int) * (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) = (3471819140793197398009349230502728586545454089652910552406151129872145953802775239042325325005358836530472758205999711875204691811838728 : Int) * 1 * 22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) = N3.frac (3471819140793197398009349230502728586545454089652910552406151129872145953802775239042325325005358836530472758205999711875204691811838728) (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77953621579709083144657712073916431233547270562856220845690665016032787021995137191436353420635357658478423645937076754202210891573906566057838579112650491096069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (179432624437 : Int) * (1113824872181489751645012665900853791643591996955469883141118174916166568646552138498546749531112265668335801265709440808888153016801681 : Int) * (77953621579709083144657712073916431233547270562856220845690665016032787021995137191436353420635357658478423645937076754202210891573906566057838579112650491096069 : Int) = (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 2378455879989 * 32774886528510929072382596516237517845075975619590663408692770165460629647591026207120501520050766371667563611070817909779343852525647584615116216721 := rfl
  have hBridge31 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) = N3.frac (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597) (77953621579709083144657712073916431233547270562856220845690665016032787021995137191436353420635357658478423645937076754202210891573906566057838579112650491096069) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2378455879989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (179432624437 : Int) * (179432624437 : Int) * (5657052373054248370640121 : Int) = (32196066712349489566969 : Int) * 2378455879989 * 2378455879989 := rfl
  have hBridge36 : (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) = N3.frac (32196066712349489566969) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G031082P05LogY ^ 2) = (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogY) := pow_two q11EdgeS002G031082P05LogY
  have hBridge38 : (q11EdgeS002G031082P05LogY ^ 2) = N3.frac (32196066712349489566969) (5657052373054248370640121) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5657052373054248370640121 - (32196066712349489566969 : Int) * 1) * (5657052373054248370640121 : Int) = (5624856306341898881073152 : Int) * 1 * 5657052373054248370640121 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2)) = N3.frac (5624856306341898881073152) (5657052373054248370640121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77953621579709083144657712073916431233547270562856220845690665016032787021995137191436353420635357658478423645937076754202210891573906566057838579112650491096069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5657052373054248370640121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77509962968237802589282423028568412853744599389479869240255820641687370756305713014808141030532708753929179347460238055567295797144587852793604056850079707824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5624856306341898881073152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 5657052373054248370640121 * (77509962968237802589282423028568412853744599389479869240255820641687370756305713014808141030532708753929179347460238055567295797144587852793604056850079707824128 : Int) = (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 77953621579709083144657712073916431233547270562856220845690665016032787021995137191436353420635357658478423645937076754202210891573906566057838579112650491096069 * (5624856306341898881073152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))) = N3.frac (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597) (77509962968237802589282423028568412853744599389479869240255820641687370756305713014808141030532708753929179347460238055567295797144587852793604056850079707824128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77509962968237802589282423028568412853744599389479869240255820641687370756305713014808141030532708753929179347460238055567295797144587852793604056850079707824128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * (38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 : Int) = (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 1 * 77509962968237802589282423028568412853744599389479869240255820641687370756305713014808141030532708753929179347460238055567295797144587852793604056850079707824128 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2)))) = N3.frac (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597) (38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G031082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G031082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G031082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((639472126107 : Int) * 1099511627776 - (1278944252213 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1278944252213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1278944252213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1278944252213 : Int) = (1 : Int) * 1099511627776 * (1278944252213 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) / q11EdgeS002G031082P05LogDown) = N3.frac (1) (1278944252213) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3471819140793197398009349230502728586545454089652910552406151129872145953802775239042325325005358836530472758205999711875204691811838728 : Int) * 38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 - (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315) * (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) = (29292725682852694675831945380194948398811283636597633763153052416441342052647808351681843703647016190252561297951317188292223754388326599470737886083735575552999 : Int) * 22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 * 38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) = N3.frac (29292725682852694675831945380194948398811283636597633763153052416441342052647808351681843703647016190252561297951317188292223754388326599470737886083735575552999) (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G031082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((29292725682852694675831945380194948398811283636597633763153052416441342052647808351681843703647016190252561297951317188292223754388326599470737886083735575552999 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) * (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Int) = (15602803842992992520723513606068883966661587030322400619542193460315626741373964748834871877607439965934886920725071403951776751256242191031581601809296830636554288753923012919 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogK : Rat) * L2.lo)) = N3.frac (15602803842992992520723513606068883966661587030322400619542193460315626741373964748834871877607439965934886920725071403951776751256242191031581601809296830636554288753923012919) (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3471819140793197398009349230502728586545454089652910552406151129872145953802775239042325325005358836530472758205999711875204691811838728 : Int) * 38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 + (199856519978730779510083960624696054673632091747369674954524535351967389871691769262148947978903173012550666631311511339026509451802364577783278597 : Int) * 22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315) * (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) = (29292725682854693241031732687990049238417530597144370084070526113190887298001328025580560621339637679732350329681442694958536869501716864565255909729513408338969 : Int) * 22966501645220419212513800678559086080639893691394215748535678807294759886905541157493938246250074343816721756007521059818154998051682315 * 38754981484118901294641211514284206426872299694739934620127910320843685378152856507404070515266354376964589673730119027783647898572293926396802028425039853912064 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) = N3.frac (29292725682854693241031732687990049238417530597144370084070526113190887298001328025580560621339637679732350329681442694958536869501716864565255909729513408338969) (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1278944252213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((29292725682854693241031732687990049238417530597144370084070526113190887298001328025580560621339637679732350329681442694958536869501716864565255909729513408338969 : Int) * 1278944252213 + (1 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) * (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) = (29292725683006204854681271599062034156735212081616685725144376798554387688964258631578280108693419619064273781499828327869872285025992426176045161713958700227609 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 * 1278944252213 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) / q11EdgeS002G031082P05LogDown)) = N3.frac (29292725683006204854681271599062034156735212081616685725144376798554387688964258631578280108693419619064273781499828327869872285025992426176045161713958700227609) (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G031082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((29292725683006204854681271599062034156735212081616685725144376798554387688964258631578280108693419619064273781499828327869872285025992426176045161713958700227609 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320) * (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Int) = (15602803843007632392229546657205633259454587680975331164788859975721924931435256427406635377052131405692113181494423640838990599275490812194399129115194027816977454088827225801 : Int) * 193774907420594506473206057571421032134361498473699673100639551604218426890764282537020352576331771884822948368650595138918239492861469631984010142125199269560320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) / q11EdgeS002G031082P05LogDown)) + ((q11EdgeS002G031082P05LogK : Rat) * L2.hi)) = N3.frac (15602803843007632392229546657205633259454587680975331164788859975721924931435256427406635377052131405692113181494423640838990599275490812194399129115194027816977454088827225801) (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (928335269112 : Int) * 18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 ≤ (15602803842992992520723513606068883966661587030322400619542193460315626741373964748834871877607439965934886920725071403951776751256242191031581601809296830636554288753923012919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3744539176486614194595233642379873373325637502882039045763815841969292241066183645732242526612214005426475559971824632367063736888867216834846081492241491619822640355967238144 rfl
  have hInt114 : (15602803842992992520723513606068883966661587030322400619542193460315626741373964748834871877607439965934886920725071403951776751256242191031581601809296830636554288753923012919 : Int) * 1099511627776 < ((928335269112 : Int)+1) * 18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14735276060615370446785654111242280112388464142940454803097835731614160640819753333277419393585441852119658279506724861319444393457571155966363381829940140380177359644032761855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogK : Rat) * L2.lo))) = N3.frac (928335269112) 1099511627776 := root129_rdn_cert (928335269112 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((928335269114 : Int)-1) * 18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 < (15602803843007632392229546657205633259454587680975331164788859975721924931435256427406635377052131405692113181494423640838990599275490812194399129115194027816977454088827225801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361432889414510213037407980806690706442316885893064989114869225119278074743310772057337615935446385124669793460524495733280441715490218603991774133171937498729935283815448575 rfl
  have hInt118 : (15602803843007632392229546657205633259454587680975331164788859975721924931435256427406635377052131405692113181494423640838990599275490812194399129115194027816977454088827225801 : Int) * 1099511627776 ≤ (928335269114 : Int) * 18479815237101984641380887753622153485714101645822493848861651573583452881885936979009661920197655857546133839478549493686508130346438372801209463322181632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17118382347687474428343479772815462779271784759929428859746782348464174807142626206952324304262209472421464046018024997953227688630948154197217689189009694501270064716184551424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) / q11EdgeS002G031082P05LogDown)) + ((q11EdgeS002G031082P05LogK : Rat) * L2.hi))) = N3.frac (928335269114) 1099511627776 := root129_rup_cert (928335269114 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G031082P05LogPositive.lo = N3.frac (116041908639) (137438953472) := rfl
  have hBridge121 : q11EdgeS002G031082P05LogPositive.hi = N3.frac (464167634557) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (928335269112 : Int) * 137438953472 = (116041908639 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogK : Rat) * L2.lo))) = q11EdgeS002G031082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (928335269114 : Int) * 549755813888 = (464167634557 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G031082P05LogY * q11EdgeS002G031082P05LogP6) / ((1 : Rat) - (q11EdgeS002G031082P05LogY ^ 2))))) + ((q11EdgeS002G031082P05LogUp - q11EdgeS002G031082P05LogDown) / q11EdgeS002G031082P05LogDown)) + ((q11EdgeS002G031082P05LogK : Rat) * L2.hi))) = q11EdgeS002G031082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G031082P05LogValue : QI := ⟨((116041908639 : Rat) / 137438953472), ((464167634557 : Rat) / 549755813888)⟩
theorem q11EdgeS002G031082P05LogValue_exact : logI q11EdgeS002G031082P05LogArgument = q11EdgeS002G031082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G031082P05LogArgument q11EdgeS002G031082P05LogK q11EdgeS002G031082P05LogPositive q11EdgeS002G031082P05LogValue q11EdgeS002G031082P05LogK_exact q11EdgeS002G031082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05LogArgument = N3.frac (37771307017441586601955307072752414009) (16236044374139458933275628063506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (16236044374139458933275628063506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16236044374139458933275628063506249999 rfl
  have hInt7 : (0 : Int) * 16236044374139458933275628063506250000 < (37771307017441586601955307072752414009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37771307017441586601955307072752414008 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G031082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P05LogPositive.lo = N3.frac (116041908639) (137438953472) := rfl
  have hBridge10 : q11EdgeS002G031082P05LogPositive.hi = N3.frac (464167634557) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G031082P05LogValue.lo = N3.frac (116041908639) (137438953472) := rfl
  have hBridge12 : q11EdgeS002G031082P05LogValue.hi = N3.frac (464167634557) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (116041908639 : Int) * 137438953472 = (116041908639 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS002G031082P05LogPositive.lo = q11EdgeS002G031082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (464167634557 : Int) * 549755813888 = (464167634557 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G031082P05LogPositive.hi = q11EdgeS002G031082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G031082P05AtanMagnitude : Rat := ((6095461662501430997 : Rat) / 785273289000000000)
def q11EdgeS002G031082P05AtanReduced : Rat := ((785273289000000000 : Rat) / 6095461662501430997)
def q11EdgeS002G031082P05AtanRatio : Rat := ((-2954368506501430997 : Rat) / 25167119939005723988)
def q11EdgeS002G031082P05AtanDown : Rat := ((-129071682955 : Rat) / 1099511627776)
def q11EdgeS002G031082P05AtanUp : Rat := ((-64535841477 : Rat) / 549755813888)
def q11EdgeS002G031082P05AtanIndex : Nat := 1
theorem q11EdgeS002G031082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G031082P05AtanArgument = q11EdgeS002G031082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G031082P05AtanArgument = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt5 : (0 : Int) * 785273289000000000 ≤ (6095461662501430997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6095461662501430997 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G031082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G031082P05AtanMagnitude = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hInt8 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6095461662501430997 : Int) * 785273289000000000 = (6095461662501430997 : Int) * 785273289000000000 := rfl
  have hBridge11 : q11EdgeS002G031082P05AtanArgument = q11EdgeS002G031082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G031082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G031082P05AtanMagnitude = q11EdgeS002G031082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G031082P05AtanMagnitude = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt5 : (1 : Int) * 785273289000000000 < (6095461662501430997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5310188373501430996 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (785273289000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 785273289000000000 * (6095461662501430997 : Int) = (785273289000000000 : Int) * 1 * (6095461662501430997 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G031082P05AtanMagnitude) = N3.frac (785273289000000000) (6095461662501430997) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G031082P05AtanReduced = N3.frac (785273289000000000) (6095461662501430997) := rfl
  have hInt14 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (785273289000000000 : Int) * 6095461662501430997 = (785273289000000000 : Int) * 6095461662501430997 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G031082P05AtanMagnitude) = q11EdgeS002G031082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G031082P05AtanIndex_exact : atIdx q11EdgeS002G031082P05AtanReduced = q11EdgeS002G031082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G031082P05AtanReduced = N3.frac (785273289000000000) (6095461662501430997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6095461662501430997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095461662501430996 rfl
  have hInt12 : (1 : Int) * 6095461662501430997 ≤ (785273289000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186724649498569003 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G031082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (6095461662501430997 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6095461662501430996 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (785273289000000000 : Int) * 8 < (3 : Int) * 6095461662501430997 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12004198675504292990 rfl
  have hBridge25 : q11EdgeS002G031082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G031082P05AtanIndex]
theorem q11EdgeS002G031082P05AtanRatio_exact : (q11EdgeS002G031082P05AtanReduced - (q11EdgeS002G031082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G031082P05AtanReduced * ((q11EdgeS002G031082P05AtanIndex : Rat) / 4)) = q11EdgeS002G031082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G031082P05AtanReduced = N3.frac (785273289000000000) (6095461662501430997) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G031082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G031082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G031082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24381846650005723988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((785273289000000000 : Int) * 4 - (1 : Int) * 6095461662501430997) * (24381846650005723988 : Int) = (-2954368506501430997 : Int) * 6095461662501430997 * 4 := rfl
  have hBridge16 : (q11EdgeS002G031082P05AtanReduced - ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2954368506501430997) (24381846650005723988) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (785273289000000000 : Int) * (1 : Int) * (6095461662501430997 : Int) = (196318322250000000 : Int) * 6095461662501430997 * 4 := rfl
  have hBridge22 : (q11EdgeS002G031082P05AtanReduced * ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (196318322250000000) (6095461662501430997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6095461662501430997 + (196318322250000000 : Int) * 1) * (6095461662501430997 : Int) = (6291779984751430997 : Int) * 1 * 6095461662501430997 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G031082P05AtanReduced * ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6291779984751430997) (6095461662501430997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24381846650005723988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6095461662501430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25167119939005723988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6291779984751430997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2954368506501430997 : Int) * 6095461662501430997 * (25167119939005723988 : Int) = (-2954368506501430997 : Int) * 24381846650005723988 * (6291779984751430997 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G031082P05AtanReduced - ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P05AtanReduced * ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2954368506501430997) (25167119939005723988) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G031082P05AtanRatio = N3.frac (-2954368506501430997) (25167119939005723988) := rfl
  have hInt35 : (25167119939005723988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25167119939005723988 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2954368506501430997 : Int) * 25167119939005723988 = (-2954368506501430997 : Int) * 25167119939005723988 := rfl
  have hBridge38 : ((q11EdgeS002G031082P05AtanReduced - ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G031082P05AtanReduced * ((q11EdgeS002G031082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G031082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G031082P05AtanDown_exact : rdn q11EdgeS002G031082P05AtanRatio = q11EdgeS002G031082P05AtanDown := by
  have hBridge1 : q11EdgeS002G031082P05AtanRatio = N3.frac (-2954368506501430997) (25167119939005723988) := rfl
  have hInt2 : 0 < (25167119939005723988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-129071682955 : Int) * 25167119939005723988 ≤ (-2954368506501430997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24267310124561651868 rfl
  have hInt4 : (-2954368506501430997 : Int) * 1099511627776 < ((-129071682955 : Int)+1) * 25167119939005723988 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899809814444072119 rfl
  have hBridge5 : (rdn q11EdgeS002G031082P05AtanRatio) = N3.frac (-129071682955) 1099511627776 := root129_rdn_cert (-129071682955 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129071682955 : Int) * 1099511627776 = (-129071682955 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G031082P05AtanRatio) = q11EdgeS002G031082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G031082P05AtanUp_exact : rup q11EdgeS002G031082P05AtanRatio = q11EdgeS002G031082P05AtanUp := by
  have hBridge1 : q11EdgeS002G031082P05AtanRatio = N3.frac (-2954368506501430997) (25167119939005723988) := rfl
  have hInt2 : 0 < (25167119939005723988 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-129071682954 : Int)-1) * 25167119939005723988 < (-2954368506501430997 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24267310124561651867 rfl
  have hInt4 : (-2954368506501430997 : Int) * 1099511627776 ≤ (-129071682954 : Int) * 25167119939005723988 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 899809814444072120 rfl
  have hBridge5 : (rup q11EdgeS002G031082P05AtanRatio) = N3.frac (-129071682954) 1099511627776 := root129_rup_cert (-129071682954 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G031082P05AtanUp = N3.frac (-64535841477) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-129071682954 : Int) * 549755813888 = (-64535841477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G031082P05AtanRatio) = q11EdgeS002G031082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G031082P05AtanH0 : Rat := ((1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G031082P05AtanH1 : Rat := ((489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G031082P05AtanH2 : Rat := ((1212500532810889507574699544922873054294785952306771250203192919302813514893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G031082P05AtanH3 : Rat := ((143155359432697292084940925375390114023277532541199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G031082P05AtanH4 : Rat := ((13148248521693396583979711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G031082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G031082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G031082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G031082P05AtanP1 : Rat := ((16659499340836037532025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G031082P05AtanP2 : Rat := ((277538918287316369026670391481954452900600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G031082P05AtanP3 : Rat := ((4623659426263893932456827946312603495505330980917564749165172515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G031082P05AtanP4 : Rat := ((77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G031082P05AtanP5 : Rat := ((1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G031082P05AtanP6 : Rat := ((21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G031082P05AtanH6_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 6 0 = q11EdgeS002G031082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G031082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G031082P05AtanH5_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 5 1 = q11EdgeS002G031082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16659499340836037532025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH6)) = q11EdgeS002G031082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 5 0 q11EdgeS002G031082P05AtanH6 q11EdgeS002G031082P05AtanH5 q11EdgeS002G031082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d2725f3d16ef23d6 : q11EdgeS002G031082P05AtanH4 = N3.frac (13148248521693396583979711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanH4_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 4 2 = q11EdgeS002G031082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH4 = N3.frac (13148248521693396583979711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2725f3d16ef23d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16659499340836037532025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16659499340836037532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH5) = N3.frac (-16659499340836037532025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16659499340836037532025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13148248521693396583979711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH5)) = N3.frac (13148248521693396583979711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13148248521693396583979711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13148248521693396583979711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH5)) = q11EdgeS002G031082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 4 1 q11EdgeS002G031082P05AtanH5 q11EdgeS002G031082P05AtanH4 q11EdgeS002G031082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_848e5fe2b249f70e : q11EdgeS002G031082P05AtanH3 = N3.frac (143155359432697292084940925375390114023277532541199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanH3_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 3 3 = q11EdgeS002G031082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH3 = N3.frac (143155359432697292084940925375390114023277532541199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_848e5fe2b249f70e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH4 = N3.frac (13148248521693396583979711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d2725f3d16ef23d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16659499340836037532025 : Int) * (13148248521693396583979711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-219043237580299545317696151931700703237112744775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH4) = N3.frac (-219043237580299545317696151931700703237112744775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-219043237580299545317696151931700703237112744775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143155359432697292084940925375390114023277532541199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH4)) = N3.frac (143155359432697292084940925375390114023277532541199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143155359432697292084940925375390114023277532541199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143155359432697292084940925375390114023277532541199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH4)) = q11EdgeS002G031082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 3 2 q11EdgeS002G031082P05AtanH4 q11EdgeS002G031082P05AtanH3 q11EdgeS002G031082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c82a9be604360207 : q11EdgeS002G031082P05AtanH2 = N3.frac (1212500532810889507574699544922873054294785952306771250203192919302813514893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanH2_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 2 4 = q11EdgeS002G031082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH2 = N3.frac (1212500532810889507574699544922873054294785952306771250203192919302813514893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c82a9be604360207
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH3 = N3.frac (143155359432697292084940925375390114023277532541199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_848e5fe2b249f70e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16659499340836037532025 : Int) * (143155359432697292084940925375390114023277532541199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2384896616106166565305124618393895434732077645606537555016035638594397975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH3) = N3.frac (-2384896616106166565305124618393895434732077645606537555016035638594397975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2384896616106166565305124618393895434732077645606537555016035638594397975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212500532810889507574699544922873054294785952306771250203192919302813514893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH3)) = N3.frac (1212500532810889507574699544922873054294785952306771250203192919302813514893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212500532810889507574699544922873054294785952306771250203192919302813514893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212500532810889507574699544922873054294785952306771250203192919302813514893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH3)) = q11EdgeS002G031082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 2 3 q11EdgeS002G031082P05AtanH3 q11EdgeS002G031082P05AtanH2 q11EdgeS002G031082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c3ed3b91e2038919 : q11EdgeS002G031082P05AtanH1 = N3.frac (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanH1_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 1 5 = q11EdgeS002G031082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH1 = N3.frac (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3ed3b91e2038919
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH2 = N3.frac (1212500532810889507574699544922873054294785952306771250203192919302813514893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c82a9be604360207
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16659499340836037532025 : Int) * (1212500532810889507574699544922873054294785952306771250203192919302813514893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-4039930365425271609856769133859724669959196029036182758936651939346799239906378573049991860389665 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH2) = N3.frac (-4039930365425271609856769133859724669959196029036182758936651939346799239906378573049991860389665) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-4039930365425271609856769133859724669959196029036182758936651939346799239906378573049991860389665 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH2)) = N3.frac (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH2)) = q11EdgeS002G031082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 1 4 q11EdgeS002G031082P05AtanH2 q11EdgeS002G031082P05AtanH1 q11EdgeS002G031082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f6c653c5738250e8 : q11EdgeS002G031082P05AtanH0 = N3.frac (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanH0_exact : hsum (-q11EdgeS002G031082P05AtanDown ^ 2) 0 6 = q11EdgeS002G031082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge8 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (-16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G031082P05AtanH0 = N3.frac (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6c653c5738250e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G031082P05AtanH1 = N3.frac (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c3ed3b91e2038919
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16659499340836037532025 : Int) * (489373074932304957423393244991306813803265548635350607098829959467585957415421588482254250221959391 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-8152710419257639240679637496042060561836593638527009672798363152751966253533895405964002095794536336735435677711411996775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH1) = N3.frac (-8152710419257639240679637496042060561836593638527009672798363152751966253533895405964002095794536336735435677711411996775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-8152710419257639240679637496042060561836593638527009672798363152751966253533895405964002095794536336735435677711411996775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH1)) = N3.frac (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G031082P05AtanDown ^ 2)) * q11EdgeS002G031082P05AtanH1)) = q11EdgeS002G031082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G031082P05AtanDown ^ 2) 0 5 q11EdgeS002G031082P05AtanH1 q11EdgeS002G031082P05AtanH0 q11EdgeS002G031082P05AtanH1_exact hBridge33
theorem q11EdgeS002G031082P05AtanP0_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G031082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G031082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_982558252bb5c17c : q11EdgeS002G031082P05AtanP1 = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP1_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G031082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP1 = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_982558252bb5c17c
  have hBridge2 : q11EdgeS002G031082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP0 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16659499340836037532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16659499340836037532025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP0 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 0 q11EdgeS002G031082P05AtanP0 q11EdgeS002G031082P05AtanP1 q11EdgeS002G031082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9fe77abc4cf1ee8c : q11EdgeS002G031082P05AtanP2 = N3.frac (277538918287316369026670391481954452900600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP2_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G031082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP2 = N3.frac (277538918287316369026670391481954452900600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9fe77abc4cf1ee8c
  have hBridge2 : q11EdgeS002G031082P05AtanP1 = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_982558252bb5c17c
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16659499340836037532025 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (277538918287316369026670391481954452900600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP1 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (277538918287316369026670391481954452900600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277538918287316369026670391481954452900600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (277538918287316369026670391481954452900600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP1 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 1 q11EdgeS002G031082P05AtanP1 q11EdgeS002G031082P05AtanP2 q11EdgeS002G031082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_509dd34c98ff4c6a : q11EdgeS002G031082P05AtanP3 = N3.frac (4623659426263893932456827946312603495505330980917564749165172515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP3_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G031082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP3 = N3.frac (4623659426263893932456827946312603495505330980917564749165172515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_509dd34c98ff4c6a
  have hBridge2 : q11EdgeS002G031082P05AtanP2 = N3.frac (277538918287316369026670391481954452900600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9fe77abc4cf1ee8c
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277538918287316369026670391481954452900600625 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4623659426263893932456827946312603495505330980917564749165172515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP2 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (4623659426263893932456827946312603495505330980917564749165172515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4623659426263893932456827946312603495505330980917564749165172515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4623659426263893932456827946312603495505330980917564749165172515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP2 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 2 q11EdgeS002G031082P05AtanP2 q11EdgeS002G031082P05AtanP3 q11EdgeS002G031082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_76e2e87252ff2034 : q11EdgeS002G031082P05AtanP4 = N3.frac (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP4_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G031082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP4 = N3.frac (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76e2e87252ff2034
  have hBridge2 : q11EdgeS002G031082P05AtanP3 = N3.frac (4623659426263893932456827946312603495505330980917564749165172515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_509dd34c98ff4c6a
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4623659426263893932456827946312603495505330980917564749165172515625 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP3 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP3 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 3 q11EdgeS002G031082P05AtanP3 q11EdgeS002G031082P05AtanP4 q11EdgeS002G031082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bb9925c92b24dfe8 : q11EdgeS002G031082P05AtanP5 = N3.frac (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP5_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G031082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP5 = N3.frac (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb9925c92b24dfe8
  have hBridge2 : q11EdgeS002G031082P05AtanP4 = N3.frac (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_76e2e87252ff2034
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77027851164093672449252323099745951848147992668612387626641550277906016196546485750390625 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP4 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP4 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 4 q11EdgeS002G031082P05AtanP4 q11EdgeS002G031082P05AtanP5 q11EdgeS002G031082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9b3d0746046cefa2 : q11EdgeS002G031082P05AtanP6 = N3.frac (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanP6_exact : (q11EdgeS002G031082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G031082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G031082P05AtanP6 = N3.frac (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b3d0746046cefa2
  have hBridge2 : q11EdgeS002G031082P05AtanP5 = N3.frac (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bb9925c92b24dfe8
  have hBridge3 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-129071682955 : Int) * (-129071682955 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16659499340836037532025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G031082P05AtanDown ^ 2) = (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanDown) := pow_two q11EdgeS002G031082P05AtanDown
  have hBridge10 : (q11EdgeS002G031082P05AtanDown ^ 2) = N3.frac (16659499340836037532025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1283245435694234942450913157384076088242702767572683045739483567504072142242055988303812423204630908304697265625 : Int) * (16659499340836037532025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G031082P05AtanP5 * (q11EdgeS002G031082P05AtanDown ^ 2)) = N3.frac (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G031082P05AtanP5 * (q11EdgeS002G031082P05AtanDown ^ 2)) = q11EdgeS002G031082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G031082P05AtanDown ^ 2) 5 q11EdgeS002G031082P05AtanP5 q11EdgeS002G031082P05AtanP6 q11EdgeS002G031082P05AtanP5_exact hBridge19
def q11EdgeS002G031082P05AtanSeries : QI := ⟨((-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095 : Rat) / (9009 * 2 ^ 520)), ((-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G031082P05AtanShifted : QI := ⟨((1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G031082P05AtanPositive : QI := ⟨((21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G031082P05AtanValue : QI := ⟨((1586235587751 : Rat) / 1099511627776), ((1586235587753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_51ccebd3b2ed6a26 : q11EdgeS002G031082P05AtanSeries.lo = N3.frac (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce01da55ccef2d0e : q11EdgeS002G031082P05AtanSeries.hi = N3.frac (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanSeries_exact : atser q11EdgeS002G031082P05AtanRatio = q11EdgeS002G031082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G031082P05AtanRatio q11EdgeS002G031082P05AtanDown q11EdgeS002G031082P05AtanUp q11EdgeS002G031082P05AtanH0 q11EdgeS002G031082P05AtanP6 q11EdgeS002G031082P05AtanSeries
    q11EdgeS002G031082P05AtanDown_exact q11EdgeS002G031082P05AtanUp_exact q11EdgeS002G031082P05AtanH0_exact q11EdgeS002G031082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05AtanDown = N3.frac (-129071682955) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G031082P05AtanUp = N3.frac (-64535841477) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G031082P05AtanH0 = N3.frac (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f6c653c5738250e8
  have hBridge7 : q11EdgeS002G031082P05AtanP6 = N3.frac (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9b3d0746046cefa2
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-129071682955 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129071682954 rfl
  have hBridge11 : q11EdgeS002G031082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-129071682955 : Int) * (1781346455094970013390872348702045168348649520792124884718848570929916835804137052472380227727340980848345462499402600912793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-229921384885031113983618780282546579729186491850093823581197147059721055355428370114083259647434055265236372472035734381918411699543315 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) = N3.frac (-229921384885031113983618780282546579729186491850093823581197147059721055355428370114083259647434055265236372472035734381918411699543315) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G031082P05AtanDown) = N3.frac (129071682955) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-129071682955) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (129071682955 : Int) * (21378226490078960812606079751644511059396071894042531943543219438142533333868064820328014022484740906040239081709585366167890869140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) = N3.frac (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat)) = N3.frac (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-229921384885031113983618780282546579729186491850093823581197147059721055355428370114083259647434055265236372472035734381918411699543315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) - (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat))) = N3.frac (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-229921384885031113983618780282546579729186491850093823581197147059721055355428370114083259647434055265236372472035734381918411699543315 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2759323671667654082920561093009705471324360965280244036302470378659926296569538026288766465014944719549745183226819941766529593562758143310546875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3613452682695956856275647632479800331382152653438996188187730035834401876936689837536809565331595585864133712395911799989030971445905256007392995894796421190345 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) + (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat))) = N3.frac (-3613452682695956856275647632479800331382152653438996188187730035834401876936689837536809565331595585864133712395911799989030971445905256007392995894796421190345) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64535841477 : Int) * 1099511627776 - (-129071682955 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G031082P05AtanUp - q11EdgeS002G031082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3613452682695956856275647632479800331382152653438996188187730035834401876936689837536809565331595585864133712395911799989030971445905256007392995894796421190345 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) + (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P05AtanUp - q11EdgeS002G031082P05AtanDown)) = N3.frac (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G031082P05AtanSeries.lo = N3.frac (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ccebd3b2ed6a26
  have hBridge53 : q11EdgeS002G031082P05AtanSeries.hi = N3.frac (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce01da55ccef2d0e
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) - (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat))) = q11EdgeS002G031082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G031082P05AtanDown * q11EdgeS002G031082P05AtanH0) + (((-q11EdgeS002G031082P05AtanDown) * q11EdgeS002G031082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G031082P05AtanUp - q11EdgeS002G031082P05AtanDown)) = q11EdgeS002G031082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_cd3d68958c5419d6 : q11EdgeS002G031082P05AtanShifted.lo = N3.frac (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e1f229dadabee27 : q11EdgeS002G031082P05AtanShifted.hi = N3.frac (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanShifted_exact : atanS q11EdgeS002G031082P05AtanReduced = q11EdgeS002G031082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G031082P05AtanReduced q11EdgeS002G031082P05AtanRatio q11EdgeS002G031082P05AtanIndex q11EdgeS002G031082P05AtanSeries q11EdgeS002G031082P05AtanShifted
    q11EdgeS002G031082P05AtanIndex_exact q11EdgeS002G031082P05AtanRatio_exact q11EdgeS002G031082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G031082P05AtanSeries.lo = N3.frac (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51ccebd3b2ed6a26
  have hBridge9 : q11EdgeS002G031082P05AtanSeries.hi = N3.frac (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce01da55ccef2d0e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3613452682699781278884579001038728229057064105222251752485608454068717100881512495383854945036031816184644425777207746812983343885193666024070978681424839159095 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G031082P05AtanSeries.lo) = N3.frac (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3613452682667833023585850858467283521938946018190507067520461310736311731887424863541782296859931748181634713227732919166558219180240165194498287732472052994761 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G031082P05AtanSeries.hi) = N3.frac (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G031082P05AtanShifted.lo = N3.frac (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3d68958c5419d6
  have hBridge21 : q11EdgeS002G031082P05AtanShifted.hi = N3.frac (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1f229dadabee27
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G031082P05AtanSeries.lo) = q11EdgeS002G031082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G031082P05AtanSeries.hi) = q11EdgeS002G031082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G031082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_340f4b87f41a5677 : q11EdgeS002G031082P05AtanPositive.lo = N3.frac (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25be182a8b89ba53 : q11EdgeS002G031082P05AtanPositive.hi = N3.frac (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G031082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G031082P05AtanPositive_exact : atanP q11EdgeS002G031082P05AtanMagnitude = q11EdgeS002G031082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G031082P05AtanMagnitude q11EdgeS002G031082P05AtanReduced q11EdgeS002G031082P05AtanShifted q11EdgeS002G031082P05AtanPositive
    q11EdgeS002G031082P05AtanReduced_exact q11EdgeS002G031082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05AtanMagnitude = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt7 : (1 : Int) * 785273289000000000 < (6095461662501430997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5310188373501430996 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G031082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G031082P05AtanShifted.lo = N3.frac (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cd3d68958c5419d6
  have hBridge24 : q11EdgeS002G031082P05AtanShifted.hi = N3.frac (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1f229dadabee27
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1889178937907712042055087650218932782401534422186620242577828457076261814155662593586763657348288838733426599678345626977484192498012769853393746793993469114915098076678629283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P05AtanShifted.hi) = N3.frac (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1889178937892477926759404216356455780238415091145918874026799496871471504522730715904137311372732679057551006324981697356638594670921861860253944367253665129108881159223597149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P05AtanShifted.lo) = N3.frac (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G031082P05AtanPositive.lo = N3.frac (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_340f4b87f41a5677
  have hBridge46 : q11EdgeS002G031082P05AtanPositive.hi = N3.frac (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25be182a8b89ba53
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G031082P05AtanShifted.hi) = q11EdgeS002G031082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G031082P05AtanShifted.lo) = q11EdgeS002G031082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G031082P05AtanValue_exact : atanI q11EdgeS002G031082P05AtanArgument = q11EdgeS002G031082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G031082P05AtanArgument q11EdgeS002G031082P05AtanMagnitude q11EdgeS002G031082P05AtanPositive q11EdgeS002G031082P05AtanValue
    q11EdgeS002G031082P05AtanMagnitude_exact q11EdgeS002G031082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05AtanArgument = N3.frac (6095461662501430997) (785273289000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (785273289000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785273288999999999 rfl
  have hInt7 : (0 : Int) * 785273289000000000 ≤ (6095461662501430997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6095461662501430997 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G031082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G031082P05AtanPositive.lo = N3.frac (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_340f4b87f41a5677
  have hBridge10 : q11EdgeS002G031082P05AtanPositive.hi = N3.frac (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25be182a8b89ba53
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1586235587751 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11943724595772690331649528161798408986314757077956830287661324573222929843625943474830758228534021789297800659145257322748489488873704759787117822623748521672957197164899991552 rfl
  have hInt13 : (21272194040552784887917880977646465674527898391745306315309953869596355340029039059021842290351598512753250226319507467432745022961719325553710025184621475028569821655467382877 : Int) * 1099511627776 < ((1586235587751 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2801263397495480721824884827561511394845107018444155056566161394366104842278913057640931902348013486588368409507337017112529643237235993221600529902595670327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G031082P05AtanPositive.lo) = N3.frac (1586235587751) 1099511627776 := root129_rdn_cert (1586235587751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1586235587753 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13948823590050099940783755173654780182934679958922794175483492158099290951185796849264636377185807801658557677359783719110822683359724151926012631138926118813317128443444330495 rfl
  have hInt17 : (21272194040568019003287289351475283531958389787732807285766782150283150576383108366542413809756678955091484270327281573433021466132073205246154923271915982779419630335554135971 : Int) * 1099511627776 ≤ (1586235587753 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 796164403218071112690657815705140198225184137478191168743993809489743734719059683207053753696227474227611391292810620750196448751216601082705721387418073186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G031082P05AtanPositive.hi) = N3.frac (1586235587753) 1099511627776 := root129_rup_cert (1586235587753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G031082P05AtanValue.lo = N3.frac (1586235587751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G031082P05AtanValue.hi = N3.frac (1586235587753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1586235587751 : Int) * 1099511627776 = (1586235587751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G031082P05AtanPositive.lo) = q11EdgeS002G031082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1586235587753 : Int) * 1099511627776 = (1586235587753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G031082P05AtanPositive.hi) = q11EdgeS002G031082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G031082P05 : EV := ⟨⟨((-325989990193 : Rat) / 549755813888), ((-651979980383 : Rat) / 1099511627776)⟩, ⟨((116041908639 : Rat) / 274877906944), ((464167634557 : Rat) / 1099511627776)⟩, ⟨((1586235587751 : Rat) / 1099511627776), ((1586235587753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G031082P05AtU_exact : edge q11EdgeS002G031082P05U q11EdgeS002G031082Y = q11EdgeS002G031082P05 := by
  refine q11Edge082_exact q11EdgeS002G031082P05U q11EdgeS002G031082Y q11EdgeS002G031082P05LogArgument q11EdgeS002G031082P05AtanArgument q11EdgeS002G031082P05LogValue q11EdgeS002G031082P05AtanValue q11EdgeS002G031082P05
    q11EdgeS002G031082P05LogArgument_exact q11EdgeS002G031082P05AtanArgument_exact q11EdgeS002G031082P05LogValue_exact q11EdgeS002G031082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G031082P05U = N3.frac (6095461662501430997) (4029397519994702500) := rfl
  have hBridge5 : q11EdgeS002G031082Y = N3.frac (314109315600000) (1611759007997881) := rfl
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
  have hInt17 : 0 < (4029397519994702500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4029397519994702499 rfl
  have hInt18 : (0 : Int) * 4029397519994702500 ≤ (6095461662501430997 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6095461662501430997 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G031082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1611759007997881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611759007997880 rfl
  have hInt22 : (0 : Int) * 1611759007997881 ≤ (314109315600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 314109315600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G031082P05LogValue.lo = N3.frac (116041908639) (137438953472) := rfl
  have hBridge25 : q11EdgeS002G031082P05LogValue.hi = N3.frac (464167634557) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (116041908639 : Int) * (274877906944 : Int) = (116041908639 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) = N3.frac (116041908639) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (464167634557 : Int) * (1099511627776 : Int) = (464167634557 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) = N3.frac (464167634557) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G031082P05AtanValue.lo = N3.frac (1586235587751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G031082P05AtanValue.hi = N3.frac (1586235587753) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((116041908639 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-158835998305 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) - (1 : Rat)) = N3.frac (-158835998305) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (221518471308297642633592832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6095461662501430997 : Int) * (-158835998305 : Int) * (221518471308297642633592832000 : Int) = (-193635747658653955179913292017 : Int) * 4029397519994702500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193635747658653955179913292017) (221518471308297642633592832000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (314109315600000 : Int) * (1586235587751 : Int) * (13844904456768602664599552 : Int) = (3892588866006487134496875 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.lo) = N3.frac (3892588866006487134496875) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (221518471308297642633592832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (221518471308297642633592832000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193635747658653955179913292017 : Int) * 13844904456768602664599552 + (3892588866006487134496875 : Int) * 221518471308297642633592832000) * (221518471308297642633592832000 : Int) = (-131354325802550161027963292017 : Int) * 221518471308297642633592832000 * 13844904456768602664599552 := rfl
  have hBridge57 : ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.lo)) = N3.frac (-131354325802550161027963292017) (221518471308297642633592832000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((464167634557 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-635343993219 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) - (1 : Rat)) = N3.frac (-635343993219) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (4029397519994702500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6095461662501430997 : Int) * (-635343993219 : Int) * (4430369426165952852671856640000 : Int) = (-3872714953166983641935764409343 : Int) * 4029397519994702500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) - (1 : Rat))) = N3.frac (-3872714953166983641935764409343) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1611759007997881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (314109315600000 : Int) * (1586235587753 : Int) * (13844904456768602664599552 : Int) = (3892588866011395092553125 : Int) * 1611759007997881 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.hi) = N3.frac (3892588866011395092553125) (13844904456768602664599552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13844904456768602664599552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4430369426165952852671856640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3872714953166983641935764409343 : Int) * 13844904456768602664599552 + (3892588866011395092553125 : Int) * 4430369426165952852671856640000) * (4430369426165952852671856640000 : Int) = (-2627086516043337212318764409343 : Int) * 4430369426165952852671856640000 * 13844904456768602664599552 := rfl
  have hBridge77 : ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.hi)) = N3.frac (-2627086516043337212318764409343) (4430369426165952852671856640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (221518471308297642633592832000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-651979980386 : Int) * 221518471308297642633592832000 ≤ (-131354325802550161027963292017 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139635679553055332482896887808 rfl
  have hInt80 : (-131354325802550161027963292017 : Int) * 1099511627776 < ((-651979980386 : Int)+1) * 221518471308297642633592832000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81882791755242310150695944191 rfl
  have hBridge81 : (rdn ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.lo))) = N3.frac (-651979980386) 1099511627776 := root129_rdn_cert (-651979980386 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4430369426165952852671856640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-651979980383 : Int)-1) * 4430369426165952852671856640000 < (-2627086516043337212318764409343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2360839937787159030283037048831 rfl
  have hInt84 : (-2627086516043337212318764409343 : Int) * 1099511627776 ≤ (-651979980383 : Int) * 4430369426165952852671856640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2069529488378793822388819591168 rfl
  have hBridge85 : (rup ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.hi))) = N3.frac (-651979980383) 1099511627776 := root129_rup_cert (-651979980383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G031082P05.g.lo = N3.frac (-325989990193) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-651979980386 : Int) * 549755813888 = (-325989990193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.lo))) = q11EdgeS002G031082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G031082P05.g.hi = N3.frac (-651979980383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-651979980383 : Int) * 1099511627776 = (-651979980383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G031082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G031082Y * q11EdgeS002G031082P05AtanValue.hi))) = q11EdgeS002G031082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G031082P05.l.lo = N3.frac (116041908639) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116041908639 : Int) * 274877906944 = (116041908639 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.lo) = q11EdgeS002G031082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G031082P05.l.hi = N3.frac (464167634557) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (464167634557 : Int) * 1099511627776 = (464167634557 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G031082P05LogValue.hi) = q11EdgeS002G031082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G031082P05.a.lo = N3.frac (1586235587751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1586235587751 : Int) * 1099511627776 = (1586235587751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G031082P05AtanValue.lo = q11EdgeS002G031082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G031082P05.a.hi = N3.frac (1586235587753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1586235587753 : Int) * 1099511627776 = (1586235587753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G031082P05AtanValue.hi = q11EdgeS002G031082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G031082P05_exact : edge (q11EdgeS002G031082X - pinnedEdge 5) q11EdgeS002G031082Y = q11EdgeS002G031082P05 := by
  rw [q11EdgeS002G031082P05U_exact]
  exact q11EdgeS002G031082P05AtU_exact

end Li2Lean.P0.Q11Data
end
