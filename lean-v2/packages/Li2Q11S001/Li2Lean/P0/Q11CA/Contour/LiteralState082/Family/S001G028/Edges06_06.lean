/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G028.Coordinates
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
def q11EdgeS001G028082P06U : Rat := ((7016096083984563234081 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082P06LogArgument : Rat := ((49588157406880327181494897171350037999914561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082P06AtanArgument : Rat := ((2338698694661521078027 : Rat) / 200707954550000000000)
theorem q11EdgeS001G028082P06U_exact : q11EdgeS001G028082X - pinnedEdge 6 = q11EdgeS001G028082P06U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (32 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (7016096083984563234081 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 6) = N3.frac (7016096083984563234081) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P06U = N3.frac (7016096083984563234081) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7016096083984563234081 : Int) * 5013827087476470845000 = (7016096083984563234081 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 6) = q11EdgeS001G028082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P06LogArgument_exact : q11EdgeS001G028082P06U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P06LogArgument := by
  have hBridge1 : q11EdgeS001G028082P06U = N3.frac (7016096083984563234081) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7016096083984563234081 : Int) * (7016096083984563234081 : Int) * (25138462063112790426880581496135014025000000 : Int) = (49225604259703523390172397171350037999914561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082P06U * q11EdgeS001G028082P06U) = N3.frac (49225604259703523390172397171350037999914561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06U ^ 2) = (q11EdgeS001G028082P06U * q11EdgeS001G028082P06U) := pow_two q11EdgeS001G028082P06U
  have hBridge8 : (q11EdgeS001G028082P06U ^ 2) = N3.frac (49225604259703523390172397171350037999914561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt10 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (120424772730000000 : Int) * (120424772730000000 : Int) * (1005538482524511617075223259845400561 : Int) = (14502125887072151652900000000000000 : Int) * 1002765417495294169 * 1002765417495294169 := rfl
  have hBridge14 : (q11EdgeS001G028082Y * q11EdgeS001G028082Y) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G028082Y ^ 2) = (q11EdgeS001G028082Y * q11EdgeS001G028082Y) := pow_two q11EdgeS001G028082Y
  have hBridge16 : (q11EdgeS001G028082Y ^ 2) = N3.frac (14502125887072151652900000000000000) (1005538482524511617075223259845400561) := hBridge15.trans hBridge14
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005538482524511617075223259845400561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49225604259703523390172397171350037999914561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P06U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P06LogArgument = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 = (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P06U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P06AtanArgument_exact : q11EdgeS001G028082P06U / q11EdgeS001G028082Y = q11EdgeS001G028082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P06U = N3.frac (7016096083984563234081) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7016096083984563234081 : Int) * 1002765417495294169 * (200707954550000000000 : Int) = (2338698694661521078027 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P06U / q11EdgeS001G028082Y) = N3.frac (2338698694661521078027) (200707954550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P06AtanArgument = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hInt10 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2338698694661521078027 : Int) * 200707954550000000000 = (2338698694661521078027 : Int) * 200707954550000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P06U / q11EdgeS001G028082Y) = q11EdgeS001G028082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P06LogK : Int := 1
def q11EdgeS001G028082P06LogDown : Rat := ((1084448912029 : Rat) / 1099511627776)
def q11EdgeS001G028082P06LogUp : Rat := ((542224456015 : Rat) / 549755813888)
def q11EdgeS001G028082P06LogY : Rat := ((-15062715747 : Rat) / 2183960539805)
theorem q11EdgeS001G028082P06LogK_exact : logRed q11EdgeS001G028082P06LogArgument = q11EdgeS001G028082P06LogK := by
  have hBridge1 : q11EdgeS001G028082P06LogArgument = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8670849614890067145587887397303128812623041 : Int) * 49588157406880327181494897171350037999914561 + (-17104127311967896569370449560759921330779532 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P06LogArgument.num = (49588157406880327181494897171350037999914561 : Int) ∧ q11EdgeS001G028082P06LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (8670849614890067145587887397303128812623041) (-17104127311967896569370449560759921330779532) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49588157406880327181494897171350037999914561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49588157406880327181494897171350037999914561 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49588157406880327181494897171350037999914561 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49588157406880327181494897171350037999914561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P06LogArgument / pow2z (1 : Int)) = N3.frac (49588157406880327181494897171350037999914561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50276924126225580853761162992270028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50276924126225580853761162992270028049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49588157406880327181494897171350037999914561 : Int) * 3 ≤ (4 : Int) * 50276924126225580853761162992270028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52343224284261341870559960455029998200256317 rfl
  have hBridge42 : (q11EdgeS001G028082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50276924126225580853761162992270028050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50276924126225580853761162992270028049999999 rfl
  have hInt45 : (2 : Int) * 50276924126225580853761162992270028050000000 ≤ (49588157406880327181494897171350037999914561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48210623968189819836962365529510057899743683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G028082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49588157406880327181494897171350037999914561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G028082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G028082P06LogDown_exact : rdn (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK) = q11EdgeS001G028082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogArgument = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49588157406880327181494897171350037999914561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK) = N3.frac (49588157406880327181494897171350037999914561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50276924126225580853761162992270028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1084448912029 : Int) * 50276924126225580853761162992270028050000000 ≤ (49588157406880327181494897171350037999914561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1587058267046414327848216957701900584446336 rfl
  have hInt18 : (49588157406880327181494897171350037999914561 : Int) * 1099511627776 < ((1084448912029 : Int)+1) * 50276924126225580853761162992270028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48689865859179166525912946034568127465553663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK)) = N3.frac (1084448912029) 1099511627776 := root129_rdn_cert (1084448912029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P06LogDown = N3.frac (1084448912029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084448912029 : Int) * 1099511627776 = (1084448912029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK)) = q11EdgeS001G028082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P06LogUp_exact : rup (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK) = q11EdgeS001G028082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogArgument = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49588157406880327181494897171350037999914561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (49588157406880327181494897171350037999914561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK) = N3.frac (49588157406880327181494897171350037999914561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50276924126225580853761162992270028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1084448912030 : Int)-1) * 50276924126225580853761162992270028050000000 < (49588157406880327181494897171350037999914561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1587058267046414327848216957701900584446335 rfl
  have hInt18 : (49588157406880327181494897171350037999914561 : Int) * 1099511627776 ≤ (1084448912030 : Int) * 50276924126225580853761162992270028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48689865859179166525912946034568127465553664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK)) = N3.frac (1084448912030) 1099511627776 := root129_rup_cert (1084448912030 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P06LogUp = N3.frac (542224456015) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1084448912030 : Int) * 549755813888 = (542224456015 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P06LogArgument / pow2z q11EdgeS001G028082P06LogK)) = q11EdgeS001G028082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P06LogY_exact : logCoordinate q11EdgeS001G028082P06LogDown = q11EdgeS001G028082P06LogY := by
  have hBridge1 : q11EdgeS001G028082P06LogDown = N3.frac (1084448912029) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1084448912029 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15062715747 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P06LogDown - (1 : Rat)) = N3.frac (-15062715747) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1084448912029 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183960539805 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P06LogDown + (1 : Rat)) = N3.frac (2183960539805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15062715747 : Int) * 1099511627776 * (2183960539805 : Int) = (-15062715747 : Int) * 1099511627776 * (2183960539805 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P06LogDown - (1 : Rat)) / (q11EdgeS001G028082P06LogDown + (1 : Rat))) = N3.frac (-15062715747) (2183960539805) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P06LogDown = ((q11EdgeS001G028082P06LogDown - (1 : Rat)) / (q11EdgeS001G028082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P06LogDown = N3.frac (-15062715747) (2183960539805) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt23 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15062715747 : Int) * 2183960539805 = (-15062715747 : Int) * 2183960539805 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P06LogDown = q11EdgeS001G028082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P06LogH0 : Rat := ((190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668 : Rat) / 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125)
def q11EdgeS001G028082P06LogH1 : Rat := ((39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181 : Rat) / 119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375)
def q11EdgeS001G028082P06LogH2 : Rat := ((1671106776966489469520234986703265809642148557626360837748894245840358376928 : Rat) / 8355249985437239402161578651999917694050952849456852859731307533343212453125)
def q11EdgeS001G028082P06LogH3 : Rat := ((250257961161867341416523206424470357589579347003367 : Rat) / 1751740915555540407499680706363485484019709324348125)
def q11EdgeS001G028082P06LogH4 : Rat := ((52468562002329891179730356 : Rat) / 472198680303109351954364475)
def q11EdgeS001G028082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P06LogP1 : Rat := ((226885405674921768009 : Rat) / 4769683639425346989438025)
def q11EdgeS001G028082P06LogP2 : Rat := ((51476987308273822811595410222394415824081 : Rat) / 22749882020201823474021827355369941350905315900625)
def q11EdgeS001G028082P06LogP3 : Rat := ((11679377148360505425384085750344266677273097451122475237624729 : Rat) / 108509740070613498729371151324674255766895491551387699477029967965496265625)
def q11EdgeS001G028082P06LogP4 : Rat := ((2649880222336184233658350593430651617015526857044133249534290326154249494339494561 : Rat) / 517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625)
def q11EdgeS001G028082P06LogP5 : Rat := ((601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049 : Rat) / 2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625)
def q11EdgeS001G028082P06LogP6 : Rat := ((136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441 : Rat) / 11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625)
theorem q11EdgeS001G028082P06LogH6_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 6 0 = q11EdgeS001G028082P06LogH6 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P06LogH5_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 5 1 = q11EdgeS001G028082P06LogH5 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4769683639425346989438025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH6)) = q11EdgeS001G028082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 5 0 q11EdgeS001G028082P06LogH6 q11EdgeS001G028082P06LogH5 q11EdgeS001G028082P06LogH6_exact hBridge32
theorem q11EdgeS001G028082P06LogH4_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 4 2 = q11EdgeS001G028082P06LogH4 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH4 = N3.frac (52468562002329891179730356) (472198680303109351954364475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52466520033678816883818275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (1 : Int) * (52466520033678816883818275 : Int) = (226885405674921768009 : Int) * 4769683639425346989438025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH5) = N3.frac (226885405674921768009) (52466520033678816883818275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52466520033678816883818275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (472198680303109351954364475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52466520033678816883818275 + (226885405674921768009 : Int) * 9) * (472198680303109351954364475 : Int) = (52468562002329891179730356 : Int) * 9 * 52466520033678816883818275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH5)) = N3.frac (52468562002329891179730356) (472198680303109351954364475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (472198680303109351954364475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (472198680303109351954364475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52468562002329891179730356 : Int) * 472198680303109351954364475 = (52468562002329891179730356 : Int) * 472198680303109351954364475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH5)) = q11EdgeS001G028082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 4 1 q11EdgeS001G028082P06LogH5 q11EdgeS001G028082P06LogH4 q11EdgeS001G028082P06LogH5_exact hBridge32
theorem q11EdgeS001G028082P06LogH3_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 3 3 = q11EdgeS001G028082P06LogH3 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH3 = N3.frac (250257961161867341416523206424470357589579347003367) (1751740915555540407499680706363485484019709324348125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH4 = N3.frac (52468562002329891179730356) (472198680303109351954364475) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (472198680303109351954364475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (250248702222220058214240100909069354859958474906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (52468562002329891179730356 : Int) * (250248702222220058214240100909069354859958474906875 : Int) = (1322705663897600326157930771571818517267442356 : Int) * 4769683639425346989438025 * 472198680303109351954364475 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH4) = N3.frac (1322705663897600326157930771571818517267442356) (250248702222220058214240100909069354859958474906875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (250248702222220058214240100909069354859958474906875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1751740915555540407499680706363485484019709324348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 250248702222220058214240100909069354859958474906875 + (1322705663897600326157930771571818517267442356 : Int) * 7) * (1751740915555540407499680706363485484019709324348125 : Int) = (250257961161867341416523206424470357589579347003367 : Int) * 7 * 250248702222220058214240100909069354859958474906875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH4)) = N3.frac (250257961161867341416523206424470357589579347003367) (1751740915555540407499680706363485484019709324348125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1751740915555540407499680706363485484019709324348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1751740915555540407499680706363485484019709324348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (250257961161867341416523206424470357589579347003367 : Int) * 1751740915555540407499680706363485484019709324348125 = (250257961161867341416523206424470357589579347003367 : Int) * 1751740915555540407499680706363485484019709324348125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH4)) = q11EdgeS001G028082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 3 2 q11EdgeS001G028082P06LogH4 q11EdgeS001G028082P06LogH3 q11EdgeS001G028082P06LogH4_exact hBridge32
theorem q11EdgeS001G028082P06LogH2_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 2 4 = q11EdgeS001G028082P06LogH2 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH2 = N3.frac (1671106776966489469520234986703265809642148557626360837748894245840358376928) (8355249985437239402161578651999917694050952849456852859731307533343212453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH3 = N3.frac (250257961161867341416523206424470357589579347003367) (1751740915555540407499680706363485484019709324348125) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1751740915555540407499680706363485484019709324348125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (250257961161867341416523206424470357589579347003367 : Int) * (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) = (56779879041589087919256303282270831957987734990265802632739171715886303 : Int) * 4769683639425346989438025 * 1751740915555540407499680706363485484019709324348125 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH3) = N3.frac (56779879041589087919256303282270831957987734990265802632739171715886303) (8355249985437239402161578651999917694050952849456852859731307533343212453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8355249985437239402161578651999917694050952849456852859731307533343212453125 + (56779879041589087919256303282270831957987734990265802632739171715886303 : Int) * 5) * (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) = (1671106776966489469520234986703265809642148557626360837748894245840358376928 : Int) * 5 * 8355249985437239402161578651999917694050952849456852859731307533343212453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH3)) = N3.frac (1671106776966489469520234986703265809642148557626360837748894245840358376928) (8355249985437239402161578651999917694050952849456852859731307533343212453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1671106776966489469520234986703265809642148557626360837748894245840358376928 : Int) * 8355249985437239402161578651999917694050952849456852859731307533343212453125 = (1671106776966489469520234986703265809642148557626360837748894245840358376928 : Int) * 8355249985437239402161578651999917694050952849456852859731307533343212453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH3)) = q11EdgeS001G028082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 2 3 q11EdgeS001G028082P06LogH3 q11EdgeS001G028082P06LogH2 q11EdgeS001G028082P06LogH3_exact hBridge32
theorem q11EdgeS001G028082P06LogH1_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 1 5 = q11EdgeS001G028082P06LogH1 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH1 = N3.frac (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181) (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH2 = N3.frac (1671106776966489469520234986703265809642148557626360837748894245840358376928) (8355249985437239402161578651999917694050952849456852859731307533343212453125) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8355249985437239402161578651999917694050952849456852859731307533343212453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (1671106776966489469520234986703265809642148557626360837748894245840358376928 : Int) * (39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125 : Int) = (379149739018152975162378381168017592270218547065182461467409836307741367681793305562419394096352 : Int) * 4769683639425346989438025 * 8355249985437239402161578651999917694050952849456852859731307533343212453125 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH2) = N3.frac (379149739018152975162378381168017592270218547065182461467409836307741367681793305562419394096352) (39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125 + (379149739018152975162378381168017592270218547065182461467409836307741367681793305562419394096352 : Int) * 3) * (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 : Int) = (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181 : Int) * 3 * 39851899158848869465124054933908416414908106746869441076524890749050656391595725424691683025405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH2)) = N3.frac (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181) (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181 : Int) * 119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 = (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181 : Int) * 119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH2)) = q11EdgeS001G028082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 1 4 q11EdgeS001G028082P06LogH2 q11EdgeS001G028082P06LogH1 q11EdgeS001G028082P06LogH2_exact hBridge32
theorem q11EdgeS001G028082P06LogH0_exact : hsum (q11EdgeS001G028082P06LogY ^ 2) 0 6 = q11EdgeS001G028082P06LogH0 := by
  have hBridge1 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt2 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge6 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge8 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P06LogH0 = N3.frac (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668) (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P06LogH1 = N3.frac (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181) (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375) := rfl
  have hInt19 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (226885405674921768009 : Int) * (39853036608065923924049542069051920467684917402510636623909292978559579615698770804608370283587367181 : Int) * (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) = (3014024126066181781416807785748996969829942673908977470556367795447051118690720392125652373865345804127938625939327437543 : Int) * 4769683639425346989438025 * 119555697476546608395372164801725249244724320240608323229574672247151969174787176274075049076215234375 := rfl
  have hBridge23 : ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH1) = N3.frac (3014024126066181781416807785748996969829942673908977470556367795447051118690720392125652373865345804127938625939327437543) (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 + (3014024126066181781416807785748996969829942673908977470556367795447051118690720392125652373865345804127938625939327437543 : Int) * 1) * (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) = (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668 : Int) * 1 * 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH1)) = N3.frac (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668) (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668 : Int) * 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 = (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668 : Int) * 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P06LogY ^ 2) * q11EdgeS001G028082P06LogH1)) = q11EdgeS001G028082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 0 5 q11EdgeS001G028082P06LogH1 q11EdgeS001G028082P06LogH0 q11EdgeS001G028082P06LogH1_exact hBridge32
theorem q11EdgeS001G028082P06LogP0_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P06LogP0 := by
  have hBridge1 : q11EdgeS001G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P06LogP1_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P06LogP1 := by
  have hBridge1 : q11EdgeS001G028082P06LogP1 = N3.frac (226885405674921768009) (4769683639425346989438025) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (226885405674921768009 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 1 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP0 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (226885405674921768009 : Int) * 4769683639425346989438025 = (226885405674921768009 : Int) * 4769683639425346989438025 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP0 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 0 q11EdgeS001G028082P06LogP0 q11EdgeS001G028082P06LogP1 q11EdgeS001G028082P06LogP0_exact hBridge19
theorem q11EdgeS001G028082P06LogP2_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P06LogP2 := by
  have hBridge1 : q11EdgeS001G028082P06LogP2 = N3.frac (51476987308273822811595410222394415824081) (22749882020201823474021827355369941350905315900625) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP1 = N3.frac (226885405674921768009) (4769683639425346989438025) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22749882020201823474021827355369941350905315900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (226885405674921768009 : Int) * (226885405674921768009 : Int) * (22749882020201823474021827355369941350905315900625 : Int) = (51476987308273822811595410222394415824081 : Int) * 4769683639425346989438025 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP1 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (51476987308273822811595410222394415824081) (22749882020201823474021827355369941350905315900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22749882020201823474021827355369941350905315900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22749882020201823474021827355369941350905315900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51476987308273822811595410222394415824081 : Int) * 22749882020201823474021827355369941350905315900625 = (51476987308273822811595410222394415824081 : Int) * 22749882020201823474021827355369941350905315900625 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP1 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 1 q11EdgeS001G028082P06LogP1 q11EdgeS001G028082P06LogP2 q11EdgeS001G028082P06LogP1_exact hBridge19
theorem q11EdgeS001G028082P06LogP3_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P06LogP3 := by
  have hBridge1 : q11EdgeS001G028082P06LogP3 = N3.frac (11679377148360505425384085750344266677273097451122475237624729) (108509740070613498729371151324674255766895491551387699477029967965496265625) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP2 = N3.frac (51476987308273822811595410222394415824081) (22749882020201823474021827355369941350905315900625) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (22749882020201823474021827355369941350905315900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108509740070613498729371151324674255766895491551387699477029967965496265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51476987308273822811595410222394415824081 : Int) * (226885405674921768009 : Int) * (108509740070613498729371151324674255766895491551387699477029967965496265625 : Int) = (11679377148360505425384085750344266677273097451122475237624729 : Int) * 22749882020201823474021827355369941350905315900625 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP2 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (11679377148360505425384085750344266677273097451122475237624729) (108509740070613498729371151324674255766895491551387699477029967965496265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108509740070613498729371151324674255766895491551387699477029967965496265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108509740070613498729371151324674255766895491551387699477029967965496265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11679377148360505425384085750344266677273097451122475237624729 : Int) * 108509740070613498729371151324674255766895491551387699477029967965496265625 = (11679377148360505425384085750344266677273097451122475237624729 : Int) * 108509740070613498729371151324674255766895491551387699477029967965496265625 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP2 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 2 q11EdgeS001G028082P06LogP2 q11EdgeS001G028082P06LogP3 q11EdgeS001G028082P06LogP2_exact hBridge19
theorem q11EdgeS001G028082P06LogP4_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P06LogP4 := by
  have hBridge1 : q11EdgeS001G028082P06LogP4 = N3.frac (2649880222336184233658350593430651617015526857044133249534290326154249494339494561) (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP3 = N3.frac (11679377148360505425384085750344266677273097451122475237624729) (108509740070613498729371151324674255766895491551387699477029967965496265625) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (108509740070613498729371151324674255766895491551387699477029967965496265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11679377148360505425384085750344266677273097451122475237624729 : Int) * (226885405674921768009 : Int) * (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 : Int) = (2649880222336184233658350593430651617015526857044133249534290326154249494339494561 : Int) * 108509740070613498729371151324674255766895491551387699477029967965496265625 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP3 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (2649880222336184233658350593430651617015526857044133249534290326154249494339494561) (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2649880222336184233658350593430651617015526857044133249534290326154249494339494561 : Int) * 517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 = (2649880222336184233658350593430651617015526857044133249534290326154249494339494561 : Int) * 517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP3 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 3 q11EdgeS001G028082P06LogP3 q11EdgeS001G028082P06LogP4 q11EdgeS001G028082P06LogP3_exact hBridge19
theorem q11EdgeS001G028082P06LogP5_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P06LogP5 := by
  have hBridge1 : q11EdgeS001G028082P06LogP5 = N3.frac (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049) (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP4 = N3.frac (2649880222336184233658350593430651617015526857044133249534290326154249494339494561) (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2649880222336184233658350593430651617015526857044133249534290326154249494339494561 : Int) * (226885405674921768009 : Int) * (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 : Int) = (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049 : Int) * 517557131933102200845766947193615797596209178530771962032790788948709823267476953567424454875390625 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP4 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049) (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049 : Int) * 2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 = (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049 : Int) * 2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP4 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 4 q11EdgeS001G028082P06LogP4 q11EdgeS001G028082P06LogP5 q11EdgeS001G028082P06LogP4_exact hBridge19
theorem q11EdgeS001G028082P06LogP6_exact : (q11EdgeS001G028082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P06LogP6 := by
  have hBridge1 : q11EdgeS001G028082P06LogP6 = N3.frac (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441) (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625) := rfl
  have hBridge2 : q11EdgeS001G028082P06LogP5 = N3.frac (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049) (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625) := rfl
  have hBridge3 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hInt4 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge8 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge10 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge9.trans hBridge8
  have hInt11 : (2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (601219149234697050679408981377948480125462432337889409555402930553754591793392753335888111785559299049 : Int) * (226885405674921768009 : Int) * (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 : Int) = (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441 : Int) * 2468583784649223377818870303710383550956567993834717656992038230880774524213147730330909189951177840749069244389371103515625 * 4769683639425346989438025 := rfl
  have hBridge15 : (q11EdgeS001G028082P06LogP5 * (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441) (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441 : Int) * 11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 = (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441 : Int) * 11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 := rfl
  have hBridge19 : (q11EdgeS001G028082P06LogP5 * (q11EdgeS001G028082P06LogY ^ 2)) = q11EdgeS001G028082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06LogY ^ 2) 5 q11EdgeS001G028082P06LogP5 q11EdgeS001G028082P06LogP6 q11EdgeS001G028082P06LogP5_exact hBridge19
def q11EdgeS001G028082P06LogPositive : QI := ⟨((746956541413 : Rat) / 1099511627776), ((746956541415 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P06LogPositive_exact : logPos q11EdgeS001G028082P06LogArgument q11EdgeS001G028082P06LogK = q11EdgeS001G028082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P06LogArgument q11EdgeS001G028082P06LogK q11EdgeS001G028082P06LogDown q11EdgeS001G028082P06LogUp q11EdgeS001G028082P06LogY q11EdgeS001G028082P06LogH0 q11EdgeS001G028082P06LogP6 q11EdgeS001G028082P06LogPositive
    q11EdgeS001G028082P06LogDown_exact q11EdgeS001G028082P06LogUp_exact q11EdgeS001G028082P06LogY_exact q11EdgeS001G028082P06LogH0_exact q11EdgeS001G028082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06LogDown = N3.frac (1084448912029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P06LogUp = N3.frac (542224456015) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P06LogY = N3.frac (-15062715747) (2183960539805) := rfl
  have hBridge7 : q11EdgeS001G028082P06LogH0 = N3.frac (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668) (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125) := rfl
  have hBridge8 : q11EdgeS001G028082P06LogP6 = N3.frac (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441) (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1084448912029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1084448912028 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183960539805 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183960539804 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15062715747 : Int) * 1 < (0 : Int) * 2183960539805 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15062715746 rfl
  have hBridge16 : q11EdgeS001G028082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P06LogY) = N3.frac (15062715747) (2183960539805) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15062715747) (2183960539805))
  have hInt18 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15062715747 : Int) * (190083965442116266273834430193485282420625565467947168565857500145615085415531065955872133278614559083482459756607514298140668 : Int) * (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) = (-2863180739517168501007730885746183020329898982564827239721005174001411140089269825541210789054270257450233134174145792917131092704698996 : Int) * 2183960539805 * 190080951417990200092053013385699533423655735525273259588386943777819638364412375235480007626240693737678331817981574970703125 := rfl
  have hBridge22 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0) = N3.frac (-2863180739517168501007730885746183020329898982564827239721005174001411140089269825541210789054270257450233134174145792917131092704698996) (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2863180739517168501007730885746183020329898982564827239721005174001411140089269825541210789054270257450233134174145792917131092704698996 : Int) * (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) = (-5726361479034337002015461771492366040659797965129654479442010348002822280178539651082421578108540514900466268348291585834262185409397992 : Int) * 1 * 415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) = N3.frac (-5726361479034337002015461771492366040659797965129654479442010348002822280178539651082421578108540514900466268348291585834262185409397992) (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25714745680692340939947590633402198065095221939127111214620082803431374596660709698366710264346677256392372848793554283022186469508266586093496725224952392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15062715747 : Int) * (136407850573645571558051784632617883345198740024858638504386319413525129357373485670976794403137931752762791834061832323441 : Int) * (25714745680692340939947590633402198065095221939127111214620082803431374596660709698366710264346677256392372848793554283022186469508266586093496725224952392578125 : Int) = (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 2183960539805 * 11774363690192104780215054190285019358546102996001750699598457117660685267969421885992842861581776387956542128936578679285487141617007685820556640625 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) = N3.frac (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427) (25714745680692340939947590633402198065095221939127111214620082803431374596660709698366710264346677256392372848793554283022186469508266586093496725224952392578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183960539805 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15062715747 : Int) * (-15062715747 : Int) * (4769683639425346989438025 : Int) = (226885405674921768009 : Int) * 2183960539805 * 2183960539805 := rfl
  have hBridge37 : (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) = N3.frac (226885405674921768009) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P06LogY ^ 2) = (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogY) := pow_two q11EdgeS001G028082P06LogY
  have hBridge39 : (q11EdgeS001G028082P06LogY ^ 2) = N3.frac (226885405674921768009) (4769683639425346989438025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4769683639425346989438025 - (226885405674921768009 : Int) * 1) * (4769683639425346989438025 : Int) = (4769456754019672067670016 : Int) * 1 * 4769683639425346989438025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2)) = N3.frac (4769456754019672067670016) (4769683639425346989438025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25714745680692340939947590633402198065095221939127111214620082803431374596660709698366710264346677256392372848793554283022186469508266586093496725224952392578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4769683639425346989438025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25713522475770034134193821481249769306886218268292805749870854546611840975126673212592766341869802141288026461651062503993033351983218344962022388531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4769456754019672067670016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 4769683639425346989438025 * (25713522475770034134193821481249769306886218268292805749870854546611840975126673212592766341869802141288026461651062503993033351983218344962022388531200000000000 : Int) = (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 25714745680692340939947590633402198065095221939127111214620082803431374596660709698366710264346677256392372848793554283022186469508266586093496725224952392578125 * (4769456754019672067670016 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))) = N3.frac (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427) (25713522475770034134193821481249769306886218268292805749870854546611840975126673212592766341869802141288026461651062503993033351983218344962022388531200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25713522475770034134193821481249769306886218268292805749870854546611840975126673212592766341869802141288026461651062503993033351983218344962022388531200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * (12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 : Int) = (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 1 * 25713522475770034134193821481249769306886218268292805749870854546611840975126673212592766341869802141288026461651062503993033351983218344962022388531200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2)))) = N3.frac (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427) (12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G028082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G028082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G028082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((542224456015 : Int) * 1099511627776 - (1084448912029 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1084448912029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1084448912029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1084448912029 : Int) = (1 : Int) * 1099511627776 * (1084448912029 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) / q11EdgeS001G028082P06LogDown) = N3.frac (1) (1084448912029) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5726361479034337002015461771492366040659797965129654479442010348002822280178539651082421578108540514900466268348291585834262185409397992 : Int) * 12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 - (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625) * (28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000 : Int) = (-390166191887691391181332749434765143638909382733587419367470057506442088379360521372430509306669917746791836412334306538318832436821260832129395392609689278909 : Int) * 415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 * 12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) = N3.frac (-390166191887691391181332749434765143638909382733587419367470057506442088379360521372430509306669917746791836412334306538318832436821260832129395392609689278909) (28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-390166191887691391181332749434765143638909382733587419367470057506442088379360521372430509306669917746791836412334306538318832436821260832129395392609689278909 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000) * (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Int) = (938252684330643104252271205590854372570145055683394477596768031960366955242770455318429787737329514595206909315315501208885674913442866539723690738414833561762382508503 : Int) * 28284874723347037547613203629374746237574840095122086324857940001273025072639340533852042976056782355416829107816168754392336687181540179458224627384320000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogK : Rat) * L2.lo)) = N3.frac (938252684330643104252271205590854372570145055683394477596768031960366955242770455318429787737329514595206909315315501208885674913442866539723690738414833561762382508503) (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5726361479034337002015461771492366040659797965129654479442010348002822280178539651082421578108540514900466268348291585834262185409397992 : Int) * 12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 + (2054672678850074133904281941027186001297534098216997385649000342001476770751521593176501021927727190825351415314606172709968347925427 : Int) * 415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625) * (20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000 : Int) = (-278690137062636707986666243138718111927559423967676342034179751283780040160408588940592146071551518885783447454092721468799423432339309605615882477677827433593 : Int) * 415129297265481857581240059804509243683463819914260103230785441842221163388271938320901131443690142178197652624650947478560873935400390625 * 12856761237885017067096910740624884653443109134146402874935427273305920487563336606296383170934901070644013230825531251996516675991609172481011194265600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) = N3.frac (-278690137062636707986666243138718111927559423967676342034179751283780040160408588940592146071551518885783447454092721468799423432339309605615882477677827433593) (20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1084448912029 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-278690137062636707986666243138718111927559423967676342034179751283780040160408588940592146071551518885783447454092721468799423432339309605615882477677827433593 : Int) * 1084448912029 + (1 : Int) * 20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000) * (141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000 : Int) = (-1950830959308045673228413146872128079402551525811664694031277958741336081764304702149734926954873010692823593575644771625826774881811410278563401753344792035151 : Int) * 20203481945247883962580859735267675883982028639372918803469957143766446480456671809894316411469130253869163648440120538851669062272528699613017590988800000000000 * 1084448912029 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) / q11EdgeS001G028082P06LogDown)) = N3.frac (-1950830959308045673228413146872128079402551525811664694031277958741336081764304702149734926954873010692823593575644771625826774881811410278563401753344792035151) (141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1950830959308045673228413146872128079402551525811664694031277958741336081764304702149734926954873010692823593575644771625826774881811410278563401753344792035151 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000) * (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Int) = (938252684331916651936057094008026568141727686601393951561552666035234970787270334270761650480900542727144368332564628873366646913846926477751476467375881952940948164137 : Int) * 141424373616735187738066018146873731187874200475610431624289700006365125363196702669260214880283911777084145539080843771961683435907700897291123136921600000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) / q11EdgeS001G028082P06LogDown)) + ((q11EdgeS001G028082P06LogK : Rat) * L2.hi)) = N3.frac (938252684331916651936057094008026568141727686601393951561552666035234970787270334270761650480900542727144368332564628873366646913846926477751476467375881952940948164137) (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746956541413 : Int) * 1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 ≤ (938252684330643104252271205590854372570145055683394477596768031960366955242770455318429787737329514595206909315315501208885674913442866539723690738414833561762382508503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145073616575948177912507627960471018455897292040312288420933131228479572967145351870262491188195642045194352805540453125095064824013529404151448845473023248083690979328 rfl
  have hInt115 : (938252684330643104252271205590854372570145055683394477596768031960366955242770455318429787737329514595206909315315501208885674913442866539723690738414833561762382508503 : Int) * 1099511627776 < ((746956541413 : Int)+1) * 1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236023782024981389842043330505092762675686696979320832910020970396179854407822447634231794752076933902893005974545911835468249979772612170957175538526976751916309020671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogK : Rat) * L2.lo))) = N3.frac (746956541413) 1099511627776 := root129_rdn_cert (746956541413 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746956541415 : Int)-1) * 1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 < (938252684331916651936057094008026568141727686601393951561552666035234970787270334270761650480900542727144368332564628873366646913846926477751476467375881952940948164137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164256704824795305981261573293544486462540099552764680020626653295753016305545468499758625668367122781984614114960790507478622200227757795947886345723746355111696269311 rfl
  have hInt119 : (938252684331916651936057094008026568141727686601393951561552666035234970787270334270761650480900542727144368332564628873366646913846926477751476467375881952940948164137 : Int) * 1099511627776 ≤ (746956541415 : Int) * 1381097398600929567754550958465563781131583989019633121330954101624659427374967799504494285940272575948087358780086364960563314803786141575108624384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1216840693776134261773289385172019294669043889466868441310327448328906411069422331004735660271905453166102744665125574453084692603558383779160738038276253644888303730688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) / q11EdgeS001G028082P06LogDown)) + ((q11EdgeS001G028082P06LogK : Rat) * L2.hi))) = N3.frac (746956541415) 1099511627776 := root129_rup_cert (746956541415 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P06LogPositive.lo = N3.frac (746956541413) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082P06LogPositive.hi = N3.frac (746956541415) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746956541413 : Int) * 1099511627776 = (746956541413 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogK : Rat) * L2.lo))) = q11EdgeS001G028082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746956541415 : Int) * 1099511627776 = (746956541415 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P06LogY * q11EdgeS001G028082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P06LogY) * q11EdgeS001G028082P06LogP6) / ((1 : Rat) - (q11EdgeS001G028082P06LogY ^ 2))))) + ((q11EdgeS001G028082P06LogUp - q11EdgeS001G028082P06LogDown) / q11EdgeS001G028082P06LogDown)) + ((q11EdgeS001G028082P06LogK : Rat) * L2.hi))) = q11EdgeS001G028082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P06LogValue : QI := ⟨((746956541413 : Rat) / 1099511627776), ((746956541415 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G028082P06LogValue_exact : logI q11EdgeS001G028082P06LogArgument = q11EdgeS001G028082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P06LogArgument q11EdgeS001G028082P06LogK q11EdgeS001G028082P06LogPositive q11EdgeS001G028082P06LogValue q11EdgeS001G028082P06LogK_exact q11EdgeS001G028082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06LogArgument = N3.frac (49588157406880327181494897171350037999914561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (49588157406880327181494897171350037999914561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49588157406880327181494897171350037999914560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P06LogPositive.lo = N3.frac (746956541413) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P06LogPositive.hi = N3.frac (746956541415) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G028082P06LogValue.lo = N3.frac (746956541413) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P06LogValue.hi = N3.frac (746956541415) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746956541413 : Int) * 1099511627776 = (746956541413 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P06LogPositive.lo = q11EdgeS001G028082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746956541415 : Int) * 1099511627776 = (746956541415 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G028082P06LogPositive.hi = q11EdgeS001G028082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P06AtanMagnitude : Rat := ((2338698694661521078027 : Rat) / 200707954550000000000)
def q11EdgeS001G028082P06AtanReduced : Rat := ((200707954550000000000 : Rat) / 2338698694661521078027)
def q11EdgeS001G028082P06AtanRatio : Rat := ((200707954550000000000 : Rat) / 2338698694661521078027)
def q11EdgeS001G028082P06AtanDown : Rat := ((11795059915 : Rat) / 137438953472)
def q11EdgeS001G028082P06AtanUp : Rat := ((94360479321 : Rat) / 1099511627776)
def q11EdgeS001G028082P06AtanIndex : Nat := 0
theorem q11EdgeS001G028082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P06AtanArgument = q11EdgeS001G028082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P06AtanArgument = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (0 : Int) * 200707954550000000000 ≤ (2338698694661521078027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2338698694661521078027 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P06AtanMagnitude = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2338698694661521078027 : Int) * 200707954550000000000 = (2338698694661521078027 : Int) * 200707954550000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P06AtanArgument = q11EdgeS001G028082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P06AtanMagnitude = q11EdgeS001G028082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P06AtanMagnitude = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt5 : (1 : Int) * 200707954550000000000 < (2338698694661521078027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137990740111521078026 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (200707954550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 200707954550000000000 * (2338698694661521078027 : Int) = (200707954550000000000 : Int) * 1 * (2338698694661521078027 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P06AtanMagnitude) = N3.frac (200707954550000000000) (2338698694661521078027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P06AtanReduced = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hInt14 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (200707954550000000000 : Int) * 2338698694661521078027 = (200707954550000000000 : Int) * 2338698694661521078027 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P06AtanMagnitude) = q11EdgeS001G028082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P06AtanIndex_exact : atIdx q11EdgeS001G028082P06AtanReduced = q11EdgeS001G028082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P06AtanReduced = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2338698694661521078027 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2338698694661521078026 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (200707954550000000000 : Int) * 8 < (1 : Int) * 2338698694661521078027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733035058261521078026 rfl
  have hBridge13 : q11EdgeS001G028082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P06AtanIndex]
theorem q11EdgeS001G028082P06AtanRatio_exact : (q11EdgeS001G028082P06AtanReduced - (q11EdgeS001G028082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P06AtanReduced * ((q11EdgeS001G028082P06AtanIndex : Rat) / 4)) = q11EdgeS001G028082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P06AtanReduced = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((200707954550000000000 : Int) * 1 - (0 : Int) * 2338698694661521078027) * (2338698694661521078027 : Int) = (200707954550000000000 : Int) * 2338698694661521078027 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P06AtanReduced - ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (200707954550000000000) (2338698694661521078027) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200707954550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2338698694661521078027 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P06AtanReduced * ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P06AtanReduced * ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (200707954550000000000 : Int) * 1 * (2338698694661521078027 : Int) = (200707954550000000000 : Int) * 2338698694661521078027 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P06AtanReduced - ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P06AtanReduced * ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (200707954550000000000) (2338698694661521078027) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P06AtanRatio = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hInt35 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2338698694661521078027 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200707954550000000000 : Int) * 2338698694661521078027 = (200707954550000000000 : Int) * 2338698694661521078027 := rfl
  have hBridge38 : ((q11EdgeS001G028082P06AtanReduced - ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P06AtanReduced * ((q11EdgeS001G028082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P06AtanDown_exact : rdn q11EdgeS001G028082P06AtanRatio = q11EdgeS001G028082P06AtanDown := by
  have hBridge1 : q11EdgeS001G028082P06AtanRatio = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hInt2 : 0 < (2338698694661521078027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94360479320 : Int) * 2338698694661521078027 ≤ (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1542471497889160098360 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 < ((94360479320 : Int)+1) * 2338698694661521078027 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796227196772360979666 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P06AtanRatio) = N3.frac (94360479320) 1099511627776 := root129_rdn_cert (94360479320 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94360479320 : Int) * 137438953472 = (11795059915 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P06AtanRatio) = q11EdgeS001G028082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P06AtanUp_exact : rup q11EdgeS001G028082P06AtanRatio = q11EdgeS001G028082P06AtanUp := by
  have hBridge1 : q11EdgeS001G028082P06AtanRatio = N3.frac (200707954550000000000) (2338698694661521078027) := rfl
  have hInt2 : 0 < (2338698694661521078027 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94360479321 : Int)-1) * 2338698694661521078027 < (200707954550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1542471497889160098359 rfl
  have hInt4 : (200707954550000000000 : Int) * 1099511627776 ≤ (94360479321 : Int) * 2338698694661521078027 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 796227196772360979667 rfl
  have hBridge5 : (rup q11EdgeS001G028082P06AtanRatio) = N3.frac (94360479321) 1099511627776 := root129_rup_cert (94360479321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P06AtanUp = N3.frac (94360479321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94360479321 : Int) * 1099511627776 = (94360479321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P06AtanRatio) = q11EdgeS001G028082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P06AtanH0 : Rat := ((1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857 : Rat) / (693 * 2 ^ 370))
def q11EdgeS001G028082P06AtanH1 : Rat := ((29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951 : Rat) / (693 * 2 ^ 296))
def q11EdgeS001G028082P06AtanH2 : Rat := ((4646378426128250305847137242532744612961720399954708817693236913302797 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G028082P06AtanH3 : Rat := ((35123246286690444180940141775233207944407509519 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G028082P06AtanH4 : Rat := ((206532014300678431137599 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G028082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P06AtanP1 : Rat := ((139123438398439807225 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G028082P06AtanP2 : Rat := ((19355331111804475793152759081495162200625 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G028082P06AtanP3 : Rat := ((2692780215614535453094608959519293449126396240737131774515625 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G028082P06AtanP4 : Rat := ((374628842447586285016159178552870955490967452099752089547922010856177792750390625 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G028082P06AtanP5 : Rat := ((52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G028082P06AtanP6 : Rat := ((7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G028082P06AtanH6_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 6 0 = q11EdgeS001G028082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P06AtanH5_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 5 1 = q11EdgeS001G028082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-139123438398439807225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH6)) = q11EdgeS001G028082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 5 0 q11EdgeS001G028082P06AtanH6 q11EdgeS001G028082P06AtanH5 q11EdgeS001G028082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e28887c6c02bda7a : q11EdgeS001G028082P06AtanH4 = N3.frac (206532014300678431137599) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanH4_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 4 2 = q11EdgeS001G028082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH4 = N3.frac (206532014300678431137599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e28887c6c02bda7a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-139123438398439807225 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-139123438398439807225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH5) = N3.frac (-139123438398439807225) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-139123438398439807225 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206532014300678431137599 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH5)) = N3.frac (206532014300678431137599) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206532014300678431137599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206532014300678431137599 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH5)) = q11EdgeS001G028082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 4 1 q11EdgeS001G028082P06AtanH5 q11EdgeS001G028082P06AtanH4 q11EdgeS001G028082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2cd4154fdc0b74fb : q11EdgeS001G028082P06AtanH3 = N3.frac (35123246286690444180940141775233207944407509519) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanH3_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 3 3 = q11EdgeS001G028082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH3 = N3.frac (35123246286690444180940141775233207944407509519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2cd4154fdc0b74fb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH4 = N3.frac (206532014300678431137599) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e28887c6c02bda7a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-139123438398439807225 : Int) * (206532014300678431137599 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-28733443968866125036062281234542383009352775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH4) = N3.frac (-28733443968866125036062281234542383009352775) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-28733443968866125036062281234542383009352775 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35123246286690444180940141775233207944407509519 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH4)) = N3.frac (35123246286690444180940141775233207944407509519) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35123246286690444180940141775233207944407509519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35123246286690444180940141775233207944407509519 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH4)) = q11EdgeS001G028082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 3 2 q11EdgeS001G028082P06AtanH4 q11EdgeS001G028082P06AtanH3 q11EdgeS001G028082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c169866264b08168 : q11EdgeS001G028082P06AtanH2 = N3.frac (4646378426128250305847137242532744612961720399954708817693236913302797) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanH2_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 2 4 = q11EdgeS001G028082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH2 = N3.frac (4646378426128250305847137242532744612961720399954708817693236913302797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c169866264b08168
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH3 = N3.frac (35123246286690444180940141775233207944407509519) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2cd4154fdc0b74fb
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-139123438398439807225 : Int) * (35123246286690444180940141775233207944407509519 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-4886466791119607715784624258681280249182974250089072931592712474775 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH3) = N3.frac (-4886466791119607715784624258681280249182974250089072931592712474775) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-4886466791119607715784624258681280249182974250089072931592712474775 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4646378426128250305847137242532744612961720399954708817693236913302797 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH3)) = N3.frac (4646378426128250305847137242532744612961720399954708817693236913302797) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4646378426128250305847137242532744612961720399954708817693236913302797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4646378426128250305847137242532744612961720399954708817693236913302797 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH3)) = q11EdgeS001G028082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 2 3 q11EdgeS001G028082P06AtanH3 q11EdgeS001G028082P06AtanH2 q11EdgeS001G028082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8469fadebbb9a12 : q11EdgeS001G028082P06AtanH1 = N3.frac (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951) (((693 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanH1_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 1 5 = q11EdgeS001G028082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH1 = N3.frac (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b8469fadebbb9a12
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH2 = N3.frac (4646378426128250305847137242532744612961720399954708817693236913302797) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_c169866264b08168
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-139123438398439807225 : Int) * (4646378426128250305847137242532744612961720399954708817693236913302797 : Int) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (-129284028548658667174988838125455182272815747755011849493740485755978807715741294946661665 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH2) = N3.frac (-129284028548658667174988838125455182272815747755011849493740485755978807715741294946661665) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 296 : Nat) : Int) + (-129284028548658667174988838125455182272815747755011849493740485755978807715741294946661665 : Int) * 3) * (((693 * 2 ^ 296 : Nat) : Int) : Int) = (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951 : Int) * 3 * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH2)) = N3.frac (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951) (((693 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) = (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951 : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH2)) = q11EdgeS001G028082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 1 4 q11EdgeS001G028082P06AtanH2 q11EdgeS001G028082P06AtanH1 q11EdgeS001G028082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0575bcc8f98b3f79 : q11EdgeS001G028082P06AtanH0 = N3.frac (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857) (((693 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanH0_exact : hsum (-q11EdgeS001G028082P06AtanDown ^ 2) 0 6 = q11EdgeS001G028082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge8 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (-139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P06AtanH0 = N3.frac (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0575bcc8f98b3f79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P06AtanH1 = N3.frac (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951) (((693 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b8469fadebbb9a12
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-139123438398439807225 : Int) * (29280422879780484203325695788284942017907759185796942769065537251797901207617432400576137951 : Int) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (-4073593108795407695357577308098569190935231735789621515742294424688026053185501026123429959740420922131446495975 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH1) = N3.frac (-4073593108795407695357577308098569190935231735789621515742294424688026053185501026123429959740420922131446495975) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 370 : Nat) : Int) + (-4073593108795407695357577308098569190935231735789621515742294424688026053185501026123429959740420922131446495975 : Int) * 1) * (((693 * 2 ^ 370 : Nat) : Int) : Int) = (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857 : Int) * 1 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH1)) = N3.frac (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857) (((693 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) = (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857 : Int) * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P06AtanDown ^ 2)) * q11EdgeS001G028082P06AtanH1)) = q11EdgeS001G028082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P06AtanDown ^ 2) 0 5 q11EdgeS001G028082P06AtanH1 q11EdgeS001G028082P06AtanH0 q11EdgeS001G028082P06AtanH1_exact hBridge33
theorem q11EdgeS001G028082P06AtanP0_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e5e51656c05ace5e : q11EdgeS001G028082P06AtanP1 = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP1_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP1 = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e5e51656c05ace5e
  have hBridge2 : q11EdgeS001G028082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP0 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139123438398439807225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (139123438398439807225 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP0 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 0 q11EdgeS001G028082P06AtanP0 q11EdgeS001G028082P06AtanP1 q11EdgeS001G028082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1d3e83bc74f20575 : q11EdgeS001G028082P06AtanP2 = N3.frac (19355331111804475793152759081495162200625) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP2_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP2 = N3.frac (19355331111804475793152759081495162200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d3e83bc74f20575
  have hBridge2 : q11EdgeS001G028082P06AtanP1 = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_e5e51656c05ace5e
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139123438398439807225 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (19355331111804475793152759081495162200625 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP1 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (19355331111804475793152759081495162200625) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19355331111804475793152759081495162200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (19355331111804475793152759081495162200625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP1 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 1 q11EdgeS001G028082P06AtanP1 q11EdgeS001G028082P06AtanP2 q11EdgeS001G028082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ac4bfb046d5779f1 : q11EdgeS001G028082P06AtanP3 = N3.frac (2692780215614535453094608959519293449126396240737131774515625) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP3_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP3 = N3.frac (2692780215614535453094608959519293449126396240737131774515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ac4bfb046d5779f1
  have hBridge2 : q11EdgeS001G028082P06AtanP2 = N3.frac (19355331111804475793152759081495162200625) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_1d3e83bc74f20575
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19355331111804475793152759081495162200625 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (2692780215614535453094608959519293449126396240737131774515625 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP2 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (2692780215614535453094608959519293449126396240737131774515625) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2692780215614535453094608959519293449126396240737131774515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (2692780215614535453094608959519293449126396240737131774515625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP2 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 2 q11EdgeS001G028082P06AtanP2 q11EdgeS001G028082P06AtanP3 q11EdgeS001G028082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c19b2031fa2a2345 : q11EdgeS001G028082P06AtanP4 = N3.frac (374628842447586285016159178552870955490967452099752089547922010856177792750390625) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP4_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP4 = N3.frac (374628842447586285016159178552870955490967452099752089547922010856177792750390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c19b2031fa2a2345
  have hBridge2 : q11EdgeS001G028082P06AtanP3 = N3.frac (2692780215614535453094608959519293449126396240737131774515625) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_ac4bfb046d5779f1
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2692780215614535453094608959519293449126396240737131774515625 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (374628842447586285016159178552870955490967452099752089547922010856177792750390625 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP3 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (374628842447586285016159178552870955490967452099752089547922010856177792750390625) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374628842447586285016159178552870955490967452099752089547922010856177792750390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (374628842447586285016159178552870955490967452099752089547922010856177792750390625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP3 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 3 q11EdgeS001G028082P06AtanP3 q11EdgeS001G028082P06AtanP4 q11EdgeS001G028082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f234ae00dec62adb : q11EdgeS001G028082P06AtanP5 = N3.frac (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP5_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP5 = N3.frac (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f234ae00dec62adb
  have hBridge2 : q11EdgeS001G028082P06AtanP4 = N3.frac (374628842447586285016159178552870955490967452099752089547922010856177792750390625) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_c19b2031fa2a2345
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374628842447586285016159178552870955490967452099752089547922010856177792750390625 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP4 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP4 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 4 q11EdgeS001G028082P06AtanP4 q11EdgeS001G028082P06AtanP5 q11EdgeS001G028082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04789147983c7219 : q11EdgeS001G028082P06AtanP6 = N3.frac (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanP6_exact : (q11EdgeS001G028082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P06AtanP6 = N3.frac (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_04789147983c7219
  have hBridge2 : q11EdgeS001G028082P06AtanP5 = N3.frac (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_f234ae00dec62adb
  have hBridge3 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11795059915 : Int) * (11795059915 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (139123438398439807225 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P06AtanDown ^ 2) = (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanDown) := pow_two q11EdgeS001G028082P06AtanDown
  have hBridge10 : (q11EdgeS001G028082P06AtanDown ^ 2) = N3.frac (139123438398439807225) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52119652684535582538837127043923641210768627858340456488965419935949761471555656536760393168447265625 : Int) * (139123438398439807225 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P06AtanP5 * (q11EdgeS001G028082P06AtanDown ^ 2)) = N3.frac (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P06AtanP5 * (q11EdgeS001G028082P06AtanDown ^ 2)) = q11EdgeS001G028082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P06AtanDown ^ 2) 5 q11EdgeS001G028082P06AtanP5 q11EdgeS001G028082P06AtanP6 q11EdgeS001G028082P06AtanP5_exact hBridge19
def q11EdgeS001G028082P06AtanSeries : QI := ⟨((4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Rat) / (9009 * 2 ^ 481)), ((4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G028082P06AtanShifted : QI := ⟨((4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Rat) / (9009 * 2 ^ 481)), ((4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Rat) / (9009 * 2 ^ 481))⟩
def q11EdgeS001G028082P06AtanPositive : QI := ⟨((7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Rat) / (859165191650390625 * 2 ^ 481)), ((7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G028082P06AtanValue : QI := ⟨((408244746917 : Rat) / 274877906944), ((816489493835 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_03c7c0fdb6220e0a : q11EdgeS001G028082P06AtanSeries.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_40caa70c2787291b : q11EdgeS001G028082P06AtanSeries.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanSeries_exact : atser q11EdgeS001G028082P06AtanRatio = q11EdgeS001G028082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P06AtanRatio q11EdgeS001G028082P06AtanDown q11EdgeS001G028082P06AtanUp q11EdgeS001G028082P06AtanH0 q11EdgeS001G028082P06AtanP6 q11EdgeS001G028082P06AtanSeries
    q11EdgeS001G028082P06AtanDown_exact q11EdgeS001G028082P06AtanUp_exact q11EdgeS001G028082P06AtanH0_exact q11EdgeS001G028082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06AtanDown = N3.frac (11795059915) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G028082P06AtanUp = N3.frac (94360479321) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G028082P06AtanH0 = N3.frac (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857) (((693 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_0575bcc8f98b3f79
  have hBridge7 : q11EdgeS001G028082P06AtanP6 = N3.frac (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_04789147983c7219
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (11795059915 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11795059915 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (11795059915 : Int) * (1662527376990165413478310317552712244219725126811119224974014012285656528856944317925908217662039763347826634392857 : Int) * (((693 * 2 ^ 407 : Nat) : Int) : Int) = (19609610021926793417737418748496917091325770295568124146776859592958864852978584693754895958114620229800036137696547963027155 : Int) * 137438953472 * ((693 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) = N3.frac (19609610021926793417737418748496917091325770295568124146776859592958864852978584693754895958114620229800036137696547963027155) (((693 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11795059915 : Int) * (7251065289605064044396100881820774949774383841833618959189214376484952870173756953752647391191218895500554218203369140625 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) = N3.frac (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat)) = N3.frac (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((19609610021926793417737418748496917091325770295568124146776859592958864852978584693754895958114620229800036137696547963027155 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) - ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat))) = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((19609610021926793417737418748496917091325770295568124146776859592958864852978584693754895958114620229800036137696547963027155 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (85526749538468557091064229893460374824319973146635419084916723392419386199650679730160360068968870094309160919414722668533935546875 : Int) * ((693 * 2 ^ 407 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4815395785704031715204538483001963817102929192363630771241132723324079615763973089461446373734766225503926312717744452033580500443811927302681558135 : Int) * ((693 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) + ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat))) = N3.frac (4815395785704031715204538483001963817102929192363630771241132723324079615763973089461446373734766225503926312717744452033580500443811927302681558135) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((94360479321 : Int) * 137438953472 - (11795059915 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G028082P06AtanUp - q11EdgeS001G028082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((4815395785704031715204538483001963817102929192363630771241132723324079615763973089461446373734766225503926312717744452033580500443811927302681558135 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 481 : Nat) : Int)) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) + ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P06AtanUp - q11EdgeS001G028082P06AtanDown)) = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P06AtanSeries.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03c7c0fdb6220e0a
  have hBridge52 : q11EdgeS001G028082P06AtanSeries.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40caa70c2787291b
  have hInt53 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) - ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat))) = q11EdgeS001G028082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanH0) + ((q11EdgeS001G028082P06AtanDown * q11EdgeS001G028082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P06AtanUp - q11EdgeS001G028082P06AtanDown)) = q11EdgeS001G028082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7bc85f232c929cf4 : q11EdgeS001G028082P06AtanShifted.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5d44a0f1770829fe : q11EdgeS001G028082P06AtanShifted.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanShifted_exact : atanS q11EdgeS001G028082P06AtanReduced = q11EdgeS001G028082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P06AtanReduced q11EdgeS001G028082P06AtanRatio q11EdgeS001G028082P06AtanIndex q11EdgeS001G028082P06AtanSeries q11EdgeS001G028082P06AtanShifted
    q11EdgeS001G028082P06AtanIndex_exact q11EdgeS001G028082P06AtanRatio_exact q11EdgeS001G028082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06AtanSeries.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_03c7c0fdb6220e0a
  have hBridge5 : q11EdgeS001G028082P06AtanSeries.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_40caa70c2787291b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P06AtanSeries.lo) = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) + (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * 1) * (((9009 * 2 ^ 481 : Nat) : Int) : Int) = (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * 1 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P06AtanSeries.hi) = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P06AtanShifted.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bc85f232c929cf4
  have hBridge17 : q11EdgeS001G028082P06AtanShifted.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d44a0f1770829fe
  have hInt18 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P06AtanSeries.lo) = q11EdgeS001G028082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) = (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P06AtanSeries.hi) = q11EdgeS001G028082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6c357a70d3981ca1 : q11EdgeS001G028082P06AtanPositive.lo = N3.frac (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e13333c05460d3e3 : q11EdgeS001G028082P06AtanPositive.hi = N3.frac (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G028082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P06AtanPositive_exact : atanP q11EdgeS001G028082P06AtanMagnitude = q11EdgeS001G028082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P06AtanMagnitude q11EdgeS001G028082P06AtanReduced q11EdgeS001G028082P06AtanShifted q11EdgeS001G028082P06AtanPositive
    q11EdgeS001G028082P06AtanReduced_exact q11EdgeS001G028082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06AtanMagnitude = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (1 : Int) * 200707954550000000000 < (2338698694661521078027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2137990740111521078026 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P06AtanShifted.lo = N3.frac (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_7bc85f232c929cf4
  have hBridge24 : q11EdgeS001G028082P06AtanShifted.hi = N3.frac (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103) (((9009 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5d44a0f1770829fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (4815395785755188668854375377353204896675296636504192919822633101488735437673491678106865138510122906565491124921939057948821531670399530631370538103 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Int) * 100000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P06AtanShifted.hi) = N3.frac (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 481 : Nat) : Int) - (4815395785703913175129678165581835602080296856284124263758351486633227921185351196192173657892660223244870721863793739536546191638193339268013589385 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Int) * 200000000000000000000 * ((9009 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P06AtanShifted.lo) = N3.frac (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P06AtanPositive.lo = N3.frac (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c357a70d3981ca1
  have hBridge46 : q11EdgeS001G028082P06AtanPositive.hi = N3.frac (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e13333c05460d3e3
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P06AtanShifted.hi) = q11EdgeS001G028082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P06AtanShifted.lo) = q11EdgeS001G028082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P06AtanValue_exact : atanI q11EdgeS001G028082P06AtanArgument = q11EdgeS001G028082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P06AtanArgument q11EdgeS001G028082P06AtanMagnitude q11EdgeS001G028082P06AtanPositive q11EdgeS001G028082P06AtanValue
    q11EdgeS001G028082P06AtanMagnitude_exact q11EdgeS001G028082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06AtanArgument = N3.frac (2338698694661521078027) (200707954550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (200707954550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200707954549999999999 rfl
  have hInt7 : (0 : Int) * 200707954550000000000 ≤ (2338698694661521078027 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2338698694661521078027 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P06AtanPositive.lo = N3.frac (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6c357a70d3981ca1
  have hBridge10 : q11EdgeS001G028082P06AtanPositive.hi = N3.frac (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_e13333c05460d3e3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632978987668 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 983721677736054675610324041601055753669128755491376853558298729073064910534176406429448441169861263346501556258631190834252479567107975067302457393967892858404864 rfl
  have hInt13 : (7966826475458033656310292735340961339714479928244025871795674172941636822219596742849884282925009644629598449881565575925667269570668170071903213697857467975512889 : Int) * 1099511627776 < ((1632978987668 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4380473705297082457514372583766420757044280795608157199879915582386471450211686262878992278911277188836054752959346765110779795231229610825254342606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P06AtanPositive.lo) = N3.frac (1632978987668) 1099511627776 := root129_rdn_cert (1632978987668 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632978987670 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 996151534979703882059502468107054176079431076837586850794920066975339881384336506924375848592389048637794338759994067155472815993146239289183963411404597911093247 rfl
  have hInt17 : (7966826475462923668479743069763009625648944180205937550925195811957616090052261416884703048619411897593356802150083576537360093768144911292378206149234104635444423 : Int) * 1099511627776 ≤ (1632978987670 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4368043848053433251065194157260422334633978474261947202643294244484196479361526162384064871488749403544761970457983888789559458805191346603372836588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G028082P06AtanPositive.hi) = N3.frac (1632978987670) 1099511627776 := root129_rup_cert (1632978987670 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P06AtanValue.lo = N3.frac (408244746917) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G028082P06AtanValue.hi = N3.frac (816489493835) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632978987668 : Int) * 274877906944 = (408244746917 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P06AtanPositive.lo) = q11EdgeS001G028082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632978987670 : Int) * 549755813888 = (816489493835 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P06AtanPositive.hi) = q11EdgeS001G028082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P06 : EV := ⟨⟨((-819865564637 : Rat) / 1099511627776), ((-409932782317 : Rat) / 549755813888)⟩, ⟨((746956541413 : Rat) / 2199023255552), ((746956541415 : Rat) / 2199023255552)⟩, ⟨((408244746917 : Rat) / 274877906944), ((816489493835 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G028082P06AtU_exact : edge q11EdgeS001G028082P06U q11EdgeS001G028082Y = q11EdgeS001G028082P06 := by
  refine q11Edge082_exact q11EdgeS001G028082P06U q11EdgeS001G028082Y q11EdgeS001G028082P06LogArgument q11EdgeS001G028082P06AtanArgument q11EdgeS001G028082P06LogValue q11EdgeS001G028082P06AtanValue q11EdgeS001G028082P06
    q11EdgeS001G028082P06LogArgument_exact q11EdgeS001G028082P06AtanArgument_exact q11EdgeS001G028082P06LogValue_exact q11EdgeS001G028082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P06U = N3.frac (7016096083984563234081) (5013827087476470845000) := rfl
  have hBridge5 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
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
  have hInt17 : 0 < (5013827087476470845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013827087476470844999 rfl
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (7016096083984563234081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7016096083984563234081 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P06LogValue.lo = N3.frac (746956541413) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P06LogValue.hi = N3.frac (746956541415) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746956541413 : Int) * (2199023255552 : Int) = (746956541413 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) = N3.frac (746956541413) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746956541415 : Int) * (2199023255552 : Int) = (746956541415 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) = N3.frac (746956541415) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P06AtanValue.lo = N3.frac (408244746917) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G028082P06AtanValue.hi = N3.frac (816489493835) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746956541413 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452066714139 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452066714139) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7016096083984563234081 : Int) * (-1452066714139 : Int) * (11025522364677311205771512381440000 : Int) = (-10187839586754970117711064769371259 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10187839586754970117711064769371259) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (408244746917 : Int) * (2153422336851037344877248512 : Int) = (384084225513250727917265625 : Int) * 1002765417495294169 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.lo) = N3.frac (384084225513250727917265625) (2153422336851037344877248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2153422336851037344877248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10187839586754970117711064769371259 : Int) * 2153422336851037344877248512 + (384084225513250727917265625 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-8221328352127126390774664769371259 : Int) * 11025522364677311205771512381440000 * 2153422336851037344877248512 := rfl
  have hBridge57 : ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.lo)) = N3.frac (-8221328352127126390774664769371259) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746956541415 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452066714137 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452066714137) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7016096083984563234081 : Int) * (-1452066714137 : Int) * (11025522364677311205771512381440000 : Int) = (-10187839586740937925543095642903097 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10187839586740937925543095642903097) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (816489493835 : Int) * (4306844673702074689754497024 : Int) = (768168451027442274371484375 : Int) * 1002765417495294169 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.hi) = N3.frac (768168451027442274371484375) (4306844673702074689754497024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4306844673702074689754497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10187839586740937925543095642903097 : Int) * 4306844673702074689754497024 + (768168451027442274371484375 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-8221328352110685703152095642903097 : Int) * 11025522364677311205771512381440000 * 4306844673702074689754497024 := rfl
  have hBridge77 : ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.hi)) = N3.frac (-8221328352110685703152095642903097) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-819865564637 : Int) * 11025522364677311205771512381440000 ≤ (-8221328352127126390774664769371259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5758726016888761626629507976790016 rfl
  have hInt80 : (-8221328352127126390774664769371259 : Int) * 1099511627776 < ((-819865564637 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5266796347788549579142004404649983 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.lo))) = N3.frac (-819865564637) 1099511627776 := root129_rdn_cert (-819865564637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-819865564634 : Int)-1) * 11025522364677311205771512381440000 < (-8221328352110685703152095642903097 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1784408497181854973177689672777727 rfl
  have hInt84 : (-8221328352110685703152095642903097 : Int) * 1099511627776 ≤ (-819865564634 : Int) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9241113867495456232593822708662272 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.hi))) = N3.frac (-819865564634) 1099511627776 := root129_rup_cert (-819865564634 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P06.g.lo = N3.frac (-819865564637) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-819865564637 : Int) * 1099511627776 = (-819865564637 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.lo))) = q11EdgeS001G028082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P06.g.hi = N3.frac (-409932782317) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-819865564634 : Int) * 549755813888 = (-409932782317 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P06AtanValue.hi))) = q11EdgeS001G028082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P06.l.lo = N3.frac (746956541413) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746956541413 : Int) * 2199023255552 = (746956541413 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.lo) = q11EdgeS001G028082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P06.l.hi = N3.frac (746956541415) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746956541415 : Int) * 2199023255552 = (746956541415 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P06LogValue.hi) = q11EdgeS001G028082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P06.a.lo = N3.frac (408244746917) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408244746917 : Int) * 274877906944 = (408244746917 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G028082P06AtanValue.lo = q11EdgeS001G028082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P06.a.hi = N3.frac (816489493835) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (816489493835 : Int) * 549755813888 = (816489493835 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G028082P06AtanValue.hi = q11EdgeS001G028082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P06_exact : edge (q11EdgeS001G028082X - pinnedEdge 6) q11EdgeS001G028082Y = q11EdgeS001G028082P06 := by
  rw [q11EdgeS001G028082P06U_exact]
  exact q11EdgeS001G028082P06AtU_exact

end Li2Lean.P0.Q11Data
end
