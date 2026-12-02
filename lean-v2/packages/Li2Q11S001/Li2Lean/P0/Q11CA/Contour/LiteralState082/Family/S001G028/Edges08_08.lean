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
def q11EdgeS001G028082P08U : Rat := ((5762639312115445522831 : Rat) / 5013827087476470845000)
def q11EdgeS001G028082P08LogArgument : Rat := ((33570564988715178951856455933285722942254561 : Rat) / 25138462063112790426880581496135014025000000)
def q11EdgeS001G028082P08AtanArgument : Rat := ((5762639312115445522831 : Rat) / 602123863650000000000)
theorem q11EdgeS001G028082P08U_exact : q11EdgeS001G028082X - pinnedEdge 8 = q11EdgeS001G028082P08U := by
  have hBridge1 : q11EdgeS001G028082X = N3.frac (12029923171461034079081) (5013827087476470845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029923171461034079081 : Int) * 32 - (40 : Int) * 5013827087476470845000) * (5013827087476470845000 : Int) = (5762639312115445522831 : Int) * 5013827087476470845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G028082X - pinnedEdge 8) = N3.frac (5762639312115445522831) (5013827087476470845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G028082P08U = N3.frac (5762639312115445522831) (5013827087476470845000) := rfl
  have hInt9 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5762639312115445522831 : Int) * 5013827087476470845000 = (5762639312115445522831 : Int) * 5013827087476470845000 := rfl
  have hBridge12 : (q11EdgeS001G028082X - pinnedEdge 8) = q11EdgeS001G028082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G028082P08LogArgument_exact : q11EdgeS001G028082P08U ^ 2 + q11EdgeS001G028082Y ^ 2 = q11EdgeS001G028082P08LogArgument := by
  have hBridge1 : q11EdgeS001G028082P08U = N3.frac (5762639312115445522831) (5013827087476470845000) := rfl
  have hInt2 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5762639312115445522831 : Int) * (5762639312115445522831 : Int) * (25138462063112790426880581496135014025000000 : Int) = (33208011841538375160533955933285722942254561 : Int) * 5013827087476470845000 * 5013827087476470845000 := rfl
  have hBridge6 : (q11EdgeS001G028082P08U * q11EdgeS001G028082P08U) = N3.frac (33208011841538375160533955933285722942254561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08U ^ 2) = (q11EdgeS001G028082P08U * q11EdgeS001G028082P08U) := pow_two q11EdgeS001G028082P08U
  have hBridge8 : (q11EdgeS001G028082P08U ^ 2) = N3.frac (33208011841538375160533955933285722942254561) (25138462063112790426880581496135014025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33208011841538375160533955933285722942254561 : Int) * 1005538482524511617075223259845400561 + (14502125887072151652900000000000000 : Int) * 25138462063112790426880581496135014025000000) * (25138462063112790426880581496135014025000000 : Int) = (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 * 1005538482524511617075223259845400561 := rfl
  have hBridge21 : ((q11EdgeS001G028082P08U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G028082P08LogArgument = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := rfl
  have hInt23 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 = (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 := rfl
  have hBridge26 : ((q11EdgeS001G028082P08U ^ 2) + (q11EdgeS001G028082Y ^ 2)) = q11EdgeS001G028082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G028082P08AtanArgument_exact : q11EdgeS001G028082P08U / q11EdgeS001G028082Y = q11EdgeS001G028082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G028082P08U = N3.frac (5762639312115445522831) (5013827087476470845000) := rfl
  have hBridge2 : q11EdgeS001G028082Y = N3.frac (120424772730000000) (1002765417495294169) := rfl
  have hInt3 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (120424772730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5762639312115445522831 : Int) * 1002765417495294169 * (602123863650000000000 : Int) = (5762639312115445522831 : Int) * 5013827087476470845000 * (120424772730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G028082P08U / q11EdgeS001G028082Y) = N3.frac (5762639312115445522831) (602123863650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G028082P08AtanArgument = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hInt10 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5762639312115445522831 : Int) * 602123863650000000000 = (5762639312115445522831 : Int) * 602123863650000000000 := rfl
  have hBridge13 : (q11EdgeS001G028082P08U / q11EdgeS001G028082Y) = q11EdgeS001G028082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G028082P08LogK : Int := 1
def q11EdgeS001G028082P08LogDown : Rat := ((734158407611 : Rat) / 1099511627776)
def q11EdgeS001G028082P08LogUp : Rat := ((183539601903 : Rat) / 274877906944)
def q11EdgeS001G028082P08LogY : Rat := ((-365353220165 : Rat) / 1833670035387)
theorem q11EdgeS001G028082P08LogK_exact : logRed q11EdgeS001G028082P08LogArgument = q11EdgeS001G028082P08LogK := by
  have hBridge1 : q11EdgeS001G028082P08LogArgument = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := rfl
  have hInt2 : (25138462063112790426880581496135014025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4562717750913652636401758340092039249083041 : Int) * 33570564988715178951856455933285722942254561 + (-6093173575919399721983406307129460218570418 : Int) * 25138462063112790426880581496135014025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G028082P08LogArgument.num = (33570564988715178951856455933285722942254561 : Int) ∧ q11EdgeS001G028082P08LogArgument.den = (25138462063112790426880581496135014025000000 : Nat) := N3.canonical hInt2 (4562717750913652636401758340092039249083041) (-6093173575919399721983406307129460218570418) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33570564988715178951856455933285722942254561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33570564988715178951856455933285722942254561 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33570564988715178951856455933285722942254561 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25138462063112790426880581496135014025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25138462063112790426880581496135014025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25138462063112790426880581496135014025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33570564988715178951856455933285722942254561 : Int) * 1 * (25138462063112790426880581496135014025000000 : Int) = (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G028082P08LogArgument / pow2z (0 : Int)) = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt41 : (4 : Int) * 25138462063112790426880581496135014025000000 < (33570564988715178951856455933285722942254561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157846713694375148047041815317112726763682 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G028082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G028082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G028082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33570564988715178951856455933285722942254561 : Int) - (Nat.log2 25138462063112790426880581496135014025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G028082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G028082P08LogDown_exact : rdn (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK) = q11EdgeS001G028082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogArgument = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33570564988715178951856455933285722942254561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK) = N3.frac (33570564988715178951856455933285722942254561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50276924126225580853761162992270028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734158407611 : Int) * 50276924126225580853761162992270028050000000 ≤ (33570564988715178951856455933285722942254561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13381476824000117781010797028956927920286336 rfl
  have hInt18 : (33570564988715178951856455933285722942254561 : Int) * 1099511627776 < ((734158407611 : Int)+1) * 50276924126225580853761162992270028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36895447302225463072750365963313100129713663 rfl
  have hBridge19 : (rdn (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK)) = N3.frac (734158407611) 1099511627776 := root129_rdn_cert (734158407611 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P08LogDown = N3.frac (734158407611) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734158407611 : Int) * 1099511627776 = (734158407611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK)) = q11EdgeS001G028082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P08LogUp_exact : rup (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK) = q11EdgeS001G028082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G028082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G028082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G028082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogArgument = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := rfl
  have hInt10 : (25138462063112790426880581496135014025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50276924126225580853761162992270028050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33570564988715178951856455933285722942254561 : Int) * 1 * (50276924126225580853761162992270028050000000 : Int) = (33570564988715178951856455933285722942254561 : Int) * 25138462063112790426880581496135014025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK) = N3.frac (33570564988715178951856455933285722942254561) (50276924126225580853761162992270028050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50276924126225580853761162992270028050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734158407612 : Int)-1) * 50276924126225580853761162992270028050000000 < (33570564988715178951856455933285722942254561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13381476824000117781010797028956927920286335 rfl
  have hInt18 : (33570564988715178951856455933285722942254561 : Int) * 1099511627776 ≤ (734158407612 : Int) * 50276924126225580853761162992270028050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36895447302225463072750365963313100129713664 rfl
  have hBridge19 : (rup (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK)) = N3.frac (734158407612) 1099511627776 := root129_rup_cert (734158407612 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G028082P08LogUp = N3.frac (183539601903) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734158407612 : Int) * 274877906944 = (183539601903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G028082P08LogArgument / pow2z q11EdgeS001G028082P08LogK)) = q11EdgeS001G028082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G028082P08LogY_exact : logCoordinate q11EdgeS001G028082P08LogDown = q11EdgeS001G028082P08LogY := by
  have hBridge1 : q11EdgeS001G028082P08LogDown = N3.frac (734158407611) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734158407611 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365353220165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G028082P08LogDown - (1 : Rat)) = N3.frac (-365353220165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734158407611 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833670035387 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G028082P08LogDown + (1 : Rat)) = N3.frac (1833670035387) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365353220165 : Int) * 1099511627776 * (1833670035387 : Int) = (-365353220165 : Int) * 1099511627776 * (1833670035387 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G028082P08LogDown - (1 : Rat)) / (q11EdgeS001G028082P08LogDown + (1 : Rat))) = N3.frac (-365353220165) (1833670035387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G028082P08LogDown = ((q11EdgeS001G028082P08LogDown - (1 : Rat)) / (q11EdgeS001G028082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G028082P08LogDown = N3.frac (-365353220165) (1833670035387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt23 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365353220165 : Int) * 1833670035387 = (-365353220165 : Int) * 1833670035387 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G028082P08LogDown = q11EdgeS001G028082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G028082P08LogH0 : Rat := ((33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148 : Rat) / 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373)
def q11EdgeS001G028082P08LogH1 : Rat := ((3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999 : Rat) / 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717)
def q11EdgeS001G028082P08LogH2 : Rat := ((3012612303538954347462887174027953232150958177015427400448363269567554172768 : Rat) / 14634835933813321745742541290309813499040670895099631282233482524560483539465)
def q11EdgeS001G028082P08LogH3 : Rat := ((128323655455157278301148074826369552849931031705671 : Rat) / 870513433780393217834706708148755744782135098348797)
def q11EdgeS001G028082P08LogH4 : Rat := ((4243016729422466090920276 : Rat) / 36985803785437780154637459)
def q11EdgeS001G028082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P08LogP1 : Rat := ((133482975484934962627225 : Rat) / 3362345798676161832239769)
def q11EdgeS001G028082P08LogP2 : Rat := ((17817704744311748221153535967018107474311200625 : Rat) / 11305369269875236595255931274659165516651105173361)
def q11EdgeS001G028082P08LogP3 : Rat := ((2378360245582774464296279110676672702885380933526809886833594062015625 : Rat) / 38012560867047588949980626728077437659845898428830211122684370193663593609)
def q11EdgeS001G028082P08LogP4 : Rat := ((317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625 : Rat) / 127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321)
def q11EdgeS001G028082P08LogP5 : Rat := ((42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625 : Rat) / 429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849)
def q11EdgeS001G028082P08LogP6 : Rat := ((5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625 : Rat) / 1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881)
theorem q11EdgeS001G028082P08LogH6_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 6 0 = q11EdgeS001G028082P08LogH6 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G028082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G028082P08LogH5_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 5 1 = q11EdgeS001G028082P08LogH5 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362345798676161832239769 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH6)) = q11EdgeS001G028082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 5 0 q11EdgeS001G028082P08LogH6 q11EdgeS001G028082P08LogH5 q11EdgeS001G028082P08LogH6_exact hBridge32
theorem q11EdgeS001G028082P08LogH4_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 4 2 = q11EdgeS001G028082P08LogH4 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH4 = N3.frac (4243016729422466090920276) (36985803785437780154637459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (1 : Int) * (36985803785437780154637459 : Int) = (133482975484934962627225 : Int) * 3362345798676161832239769 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH5) = N3.frac (133482975484934962627225) (36985803785437780154637459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36985803785437780154637459 + (133482975484934962627225 : Int) * 9) * (36985803785437780154637459 : Int) = (4243016729422466090920276 : Int) * 9 * 36985803785437780154637459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH5)) = N3.frac (4243016729422466090920276) (36985803785437780154637459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4243016729422466090920276 : Int) * 36985803785437780154637459 = (4243016729422466090920276 : Int) * 36985803785437780154637459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH5)) = q11EdgeS001G028082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 4 1 q11EdgeS001G028082P08LogH5 q11EdgeS001G028082P08LogH4 q11EdgeS001G028082P08LogH5_exact hBridge32
theorem q11EdgeS001G028082P08LogH3_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 3 3 = q11EdgeS001G028082P08LogH3 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH3 = N3.frac (128323655455157278301148074826369552849931031705671) (870513433780393217834706708148755744782135098348797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH4 = N3.frac (4243016729422466090920276) (36985803785437780154637459) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36985803785437780154637459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124359061968627602547815244021250820683162156906971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (4243016729422466090920276 : Int) * (124359061968627602547815244021250820683162156906971 : Int) = (566370498075667964761832972159818880966982114100 : Int) * 3362345798676161832239769 * 36985803785437780154637459 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH4) = N3.frac (566370498075667964761832972159818880966982114100) (124359061968627602547815244021250820683162156906971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124359061968627602547815244021250820683162156906971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (870513433780393217834706708148755744782135098348797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124359061968627602547815244021250820683162156906971 + (566370498075667964761832972159818880966982114100 : Int) * 7) * (870513433780393217834706708148755744782135098348797 : Int) = (128323655455157278301148074826369552849931031705671 : Int) * 7 * 124359061968627602547815244021250820683162156906971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH4)) = N3.frac (128323655455157278301148074826369552849931031705671) (870513433780393217834706708148755744782135098348797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (870513433780393217834706708148755744782135098348797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (870513433780393217834706708148755744782135098348797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128323655455157278301148074826369552849931031705671 : Int) * 870513433780393217834706708148755744782135098348797 = (128323655455157278301148074826369552849931031705671 : Int) * 870513433780393217834706708148755744782135098348797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH4)) = q11EdgeS001G028082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 3 2 q11EdgeS001G028082P08LogH4 q11EdgeS001G028082P08LogH3 q11EdgeS001G028082P08LogH4_exact hBridge32
theorem q11EdgeS001G028082P08LogH2_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 2 4 = q11EdgeS001G028082P08LogH2 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH2 = N3.frac (3012612303538954347462887174027953232150958177015427400448363269567554172768) (14634835933813321745742541290309813499040670895099631282233482524560483539465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH3 = N3.frac (128323655455157278301148074826369552849931031705671) (870513433780393217834706708148755744782135098348797) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (870513433780393217834706708148755744782135098348797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2926967186762664349148508258061962699808134179019926256446696504912096707893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (128323655455157278301148074826369552849931031705671 : Int) * (2926967186762664349148508258061962699808134179019926256446696504912096707893 : Int) = (17129023355257999662875783193198106468564799599100228800333352931091492975 : Int) * 3362345798676161832239769 * 870513433780393217834706708148755744782135098348797 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH3) = N3.frac (17129023355257999662875783193198106468564799599100228800333352931091492975) (2926967186762664349148508258061962699808134179019926256446696504912096707893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2926967186762664349148508258061962699808134179019926256446696504912096707893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14634835933813321745742541290309813499040670895099631282233482524560483539465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2926967186762664349148508258061962699808134179019926256446696504912096707893 + (17129023355257999662875783193198106468564799599100228800333352931091492975 : Int) * 5) * (14634835933813321745742541290309813499040670895099631282233482524560483539465 : Int) = (3012612303538954347462887174027953232150958177015427400448363269567554172768 : Int) * 5 * 2926967186762664349148508258061962699808134179019926256446696504912096707893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH3)) = N3.frac (3012612303538954347462887174027953232150958177015427400448363269567554172768) (14634835933813321745742541290309813499040670895099631282233482524560483539465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14634835933813321745742541290309813499040670895099631282233482524560483539465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14634835933813321745742541290309813499040670895099631282233482524560483539465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3012612303538954347462887174027953232150958177015427400448363269567554172768 : Int) * 14634835933813321745742541290309813499040670895099631282233482524560483539465 = (3012612303538954347462887174027953232150958177015427400448363269567554172768 : Int) * 14634835933813321745742541290309813499040670895099631282233482524560483539465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH3)) = q11EdgeS001G028082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 2 3 q11EdgeS001G028082P08LogH3 q11EdgeS001G028082P08LogH2 q11EdgeS001G028082P08LogH3_exact hBridge32
theorem q11EdgeS001G028082P08LogH1_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 1 5 = q11EdgeS001G028082P08LogH1 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH1 = N3.frac (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999) (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH2 = N3.frac (3012612303538954347462887174027953232150958177015427400448363269567554172768) (14634835933813321745742541290309813499040670895099631282233482524560483539465) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14634835933813321745742541290309813499040670895099631282233482524560483539465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (3012612303538954347462887174027953232150958177015427400448363269567554172768 : Int) * (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) = (80426490851780737903102185234492911864663568373836183635762833106258274158179783151740136166081760 : Int) * 3362345798676161832239769 * 14634835933813321745742541290309813499040670895099631282233482524560483539465 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH2) = N3.frac (80426490851780737903102185234492911864663568373836183635762833106258274158179783151740136166081760) (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 + (80426490851780737903102185234492911864663568373836183635762833106258274158179783151740136166081760 : Int) * 3) * (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) = (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999 : Int) * 3 * 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH2)) = N3.frac (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999) (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999 : Int) * 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 = (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999 : Int) * 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH2)) = q11EdgeS001G028082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 1 4 q11EdgeS001G028082P08LogH2 q11EdgeS001G028082P08LogH1 q11EdgeS001G028082P08LogH2_exact hBridge32
theorem q11EdgeS001G028082P08LogH0_exact : hsum (q11EdgeS001G028082P08LogY ^ 2) 0 6 = q11EdgeS001G028082P08LogH0 := by
  have hBridge1 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt2 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge6 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge8 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G028082P08LogH0 = N3.frac (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148) (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G028082P08LogH1 = N3.frac (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999) (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717) := rfl
  have hInt19 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133482975484934962627225 : Int) * (3360918431943257135753441148696886298365300071104843382366311576541526121773176538775196221343013999 : Int) * (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) = (448625392657947847857903239773911038128050921366287992179317669756197282729530719476257507013045964725957557502404993522775 : Int) * 3362345798676161832239769 * 9841475823274429193551016890387180159501909508193021596191646230305803542844990266870368255530796717 := rfl
  have hBridge23 : ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH1) = N3.frac (448625392657947847857903239773911038128050921366287992179317669756197282729530719476257507013045964725957557502404993522775) (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 + (448625392657947847857903239773911038128050921366287992179317669756197282729530719476257507013045964725957557502404993522775 : Int) * 1) * (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) = (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148 : Int) * 1 * 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH1)) = N3.frac (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148) (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148 : Int) * 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 = (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148 : Int) * 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G028082P08LogY ^ 2) * q11EdgeS001G028082P08LogH1)) = q11EdgeS001G028082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 0 5 q11EdgeS001G028082P08LogH1 q11EdgeS001G028082P08LogH0 q11EdgeS001G028082P08LogH1_exact hBridge32
theorem q11EdgeS001G028082P08LogP0_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P08LogP0 := by
  have hBridge1 : q11EdgeS001G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G028082P08LogP1_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P08LogP1 := by
  have hBridge1 : q11EdgeS001G028082P08LogP1 = N3.frac (133482975484934962627225) (3362345798676161832239769) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133482975484934962627225 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP0 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133482975484934962627225 : Int) * 3362345798676161832239769 = (133482975484934962627225 : Int) * 3362345798676161832239769 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP0 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 0 q11EdgeS001G028082P08LogP0 q11EdgeS001G028082P08LogP1 q11EdgeS001G028082P08LogP0_exact hBridge19
theorem q11EdgeS001G028082P08LogP2_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P08LogP2 := by
  have hBridge1 : q11EdgeS001G028082P08LogP2 = N3.frac (17817704744311748221153535967018107474311200625) (11305369269875236595255931274659165516651105173361) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP1 = N3.frac (133482975484934962627225) (3362345798676161832239769) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11305369269875236595255931274659165516651105173361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133482975484934962627225 : Int) * (133482975484934962627225 : Int) * (11305369269875236595255931274659165516651105173361 : Int) = (17817704744311748221153535967018107474311200625 : Int) * 3362345798676161832239769 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP1 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (17817704744311748221153535967018107474311200625) (11305369269875236595255931274659165516651105173361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11305369269875236595255931274659165516651105173361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11305369269875236595255931274659165516651105173361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17817704744311748221153535967018107474311200625 : Int) * 11305369269875236595255931274659165516651105173361 = (17817704744311748221153535967018107474311200625 : Int) * 11305369269875236595255931274659165516651105173361 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP1 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 1 q11EdgeS001G028082P08LogP1 q11EdgeS001G028082P08LogP2 q11EdgeS001G028082P08LogP1_exact hBridge19
theorem q11EdgeS001G028082P08LogP3_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P08LogP3 := by
  have hBridge1 : q11EdgeS001G028082P08LogP3 = N3.frac (2378360245582774464296279110676672702885380933526809886833594062015625) (38012560867047588949980626728077437659845898428830211122684370193663593609) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP2 = N3.frac (17817704744311748221153535967018107474311200625) (11305369269875236595255931274659165516651105173361) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (11305369269875236595255931274659165516651105173361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38012560867047588949980626728077437659845898428830211122684370193663593609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17817704744311748221153535967018107474311200625 : Int) * (133482975484934962627225 : Int) * (38012560867047588949980626728077437659845898428830211122684370193663593609 : Int) = (2378360245582774464296279110676672702885380933526809886833594062015625 : Int) * 11305369269875236595255931274659165516651105173361 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP2 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (2378360245582774464296279110676672702885380933526809886833594062015625) (38012560867047588949980626728077437659845898428830211122684370193663593609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38012560867047588949980626728077437659845898428830211122684370193663593609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38012560867047588949980626728077437659845898428830211122684370193663593609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2378360245582774464296279110676672702885380933526809886833594062015625 : Int) * 38012560867047588949980626728077437659845898428830211122684370193663593609 = (2378360245582774464296279110676672702885380933526809886833594062015625 : Int) * 38012560867047588949980626728077437659845898428830211122684370193663593609 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP2 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 2 q11EdgeS001G028082P08LogP2 q11EdgeS001G028082P08LogP3 q11EdgeS001G028082P08LogP2_exact hBridge19
theorem q11EdgeS001G028082P08LogP4_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P08LogP4 := by
  have hBridge1 : q11EdgeS001G028082P08LogP4 = N3.frac (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625) (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP3 = N3.frac (2378360245582774464296279110676672702885380933526809886833594062015625) (38012560867047588949980626728077437659845898428830211122684370193663593609) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (38012560867047588949980626728077437659845898428830211122684370193663593609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2378360245582774464296279110676672702885380933526809886833594062015625 : Int) * (133482975484934962627225 : Int) * (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 : Int) = (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625 : Int) * 38012560867047588949980626728077437659845898428830211122684370193663593609 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP3 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625) (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625 : Int) * 127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 = (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625 : Int) * 127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP3 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 3 q11EdgeS001G028082P08LogP3 q11EdgeS001G028082P08LogP4 q11EdgeS001G028082P08LogP3_exact hBridge19
theorem q11EdgeS001G028082P08LogP5_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P08LogP5 := by
  have hBridge1 : q11EdgeS001G028082P08LogP5 = N3.frac (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625) (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP4 = N3.frac (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625) (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317470602355469381054059024857218716128051467669771355376592599824406689540548788329000390625 : Int) * (133482975484934962627225 : Int) * (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 : Int) = (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625 : Int) * 127811374328239340175987232342690651422102720885623657093398002990984461595389483985329457864036321 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP4 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625) (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625 : Int) * 429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 = (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625 : Int) * 429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP4 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 4 q11EdgeS001G028082P08LogP4 q11EdgeS001G028082P08LogP5 q11EdgeS001G028082P08LogP4_exact hBridge19
theorem q11EdgeS001G028082P08LogP6_exact : (q11EdgeS001G028082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P08LogP6 := by
  have hBridge1 : q11EdgeS001G028082P08LogP6 = N3.frac (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625) (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881) := rfl
  have hBridge2 : q11EdgeS001G028082P08LogP5 = N3.frac (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625) (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849) := rfl
  have hBridge3 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hInt4 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge8 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge10 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge9.trans hBridge8
  have hInt11 : (429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42376920631402655192996587819563420150977376254991832917351708164955048991186993488555560891327671060376801259765625 : Int) * (133482975484934962627225 : Int) * (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 : Int) = (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625 : Int) * 429746037495581791225888538168269955607089453280560517884413770625164923773702686466478345912080547772321222504502196649849 * 3362345798676161832239769 := rfl
  have hBridge15 : (q11EdgeS001G028082P08LogP5 * (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625) (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625 : Int) * 1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 = (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625 : Int) * 1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 := rfl
  have hBridge19 : (q11EdgeS001G028082P08LogP5 * (q11EdgeS001G028082P08LogY ^ 2)) = q11EdgeS001G028082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08LogY ^ 2) 5 q11EdgeS001G028082P08LogP5 q11EdgeS001G028082P08LogP6 q11EdgeS001G028082P08LogP5_exact hBridge19
def q11EdgeS001G028082P08LogPositive : QI := ⟨((318034412469 : Rat) / 1099511627776), ((79508604011 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082P08LogPositive_exact : logPos q11EdgeS001G028082P08LogArgument q11EdgeS001G028082P08LogK = q11EdgeS001G028082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G028082P08LogArgument q11EdgeS001G028082P08LogK q11EdgeS001G028082P08LogDown q11EdgeS001G028082P08LogUp q11EdgeS001G028082P08LogY q11EdgeS001G028082P08LogH0 q11EdgeS001G028082P08LogP6 q11EdgeS001G028082P08LogPositive
    q11EdgeS001G028082P08LogDown_exact q11EdgeS001G028082P08LogUp_exact q11EdgeS001G028082P08LogY_exact q11EdgeS001G028082P08LogH0_exact q11EdgeS001G028082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08LogDown = N3.frac (734158407611) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P08LogUp = N3.frac (183539601903) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G028082P08LogY = N3.frac (-365353220165) (1833670035387) := rfl
  have hBridge7 : q11EdgeS001G028082P08LogH0 = N3.frac (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148) (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373) := rfl
  have hBridge8 : q11EdgeS001G028082P08LogP6 = N3.frac (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625) (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734158407611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734158407610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G028082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833670035387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833670035386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365353220165 : Int) * 1 < (0 : Int) * 1833670035387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365353220164 rfl
  have hBridge16 : q11EdgeS001G028082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G028082P08LogY) = N3.frac (365353220165) (1833670035387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365353220165) (1833670035387))
  have hInt18 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365353220165 : Int) * (33539070279817745772251320678730697619873938823969447869279178007893896413304637577395090142243248143194691690349074135561148 : Int) * (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) = (-12253607328071661027203334711648313800257844650699450866618245662568284844249793088029560595929018605845337639603401288353579161064149420 : Int) * 1833670035387 * 33090444887159797924393417438956786581745887902603159877099860338137699130575106857918832635230202178468734132846669142038373 := rfl
  have hBridge22 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0) = N3.frac (-12253607328071661027203334711648313800257844650699450866618245662568284844249793088029560595929018605845337639603401288353579161064149420) (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12253607328071661027203334711648313800257844650699450866618245662568284844249793088029560595929018605845337639603401288353579161064149420 : Int) * (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) = (-24507214656143322054406669423296627600515689301398901733236491325136569688499586176059121191858037211690675279206802576707158322128298840 : Int) * 1 * 60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) = N3.frac (-24507214656143322054406669423296627600515689301398901733236491325136569688499586176059121191858037211690675279206802576707158322128298840) (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2649570289306613369248756649055532627418433225670975324621315811556418851949985786560543982503521705538521745333713006281256861283838375263152506042228325403947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365353220165 : Int) * (5656597457768555260706510352750521906764344142840582879781986754813542821807880240171358346332269579544432028412585733165209658437744140625 : Int) * (2649570289306613369248756649055532627418433225670975324621315811556418851949985786560543982503521705538521745333713006281256861283838375263152506042228325403947 : Int) = (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 1833670035387 * 1444954783670997747404472648651861572461243168609926168297380932238079808712066836271867264748267031631425663828525874547334983217970149551905644881 := rfl
  have hBridge32 : ((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) = N3.frac (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125) (2649570289306613369248756649055532627418433225670975324621315811556418851949985786560543982503521705538521745333713006281256861283838375263152506042228325403947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833670035387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365353220165 : Int) * (-365353220165 : Int) * (3362345798676161832239769 : Int) = (133482975484934962627225 : Int) * 1833670035387 * 1833670035387 := rfl
  have hBridge37 : (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) = N3.frac (133482975484934962627225) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G028082P08LogY ^ 2) = (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogY) := pow_two q11EdgeS001G028082P08LogY
  have hBridge39 : (q11EdgeS001G028082P08LogY ^ 2) = N3.frac (133482975484934962627225) (3362345798676161832239769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3362345798676161832239769 - (133482975484934962627225 : Int) * 1) * (3362345798676161832239769 : Int) = (3228862823191226869612544 : Int) * 1 * 3362345798676161832239769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2)) = N3.frac (3228862823191226869612544) (3362345798676161832239769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2649570289306613369248756649055532627418433225670975324621315811556418851949985786560543982503521705538521745333713006281256861283838375263152506042228325403947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3362345798676161832239769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2544384045193239821053376310834385257407273623517375279196098804265731306130138170582073389167776059819871500886743096448155603095597686116719836798484607926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228862823191226869612544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 3362345798676161832239769 * (2544384045193239821053376310834385257407273623517375279196098804265731306130138170582073389167776059819871500886743096448155603095597686116719836798484607926272 : Int) = (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 2649570289306613369248756649055532627418433225670975324621315811556418851949985786560543982503521705538521745333713006281256861283838375263152506042228325403947 * (3228862823191226869612544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))) = N3.frac (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125) (2544384045193239821053376310834385257407273623517375279196098804265731306130138170582073389167776059819871500886743096448155603095597686116719836798484607926272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2544384045193239821053376310834385257407273623517375279196098804265731306130138170582073389167776059819871500886743096448155603095597686116719836798484607926272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * (1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 : Int) = (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 1 * 2544384045193239821053376310834385257407273623517375279196098804265731306130138170582073389167776059819871500886743096448155603095597686116719836798484607926272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2)))) = N3.frac (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125) (1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G028082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G028082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G028082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G028082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183539601903 : Int) * 1099511627776 - (734158407611 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734158407611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734158407611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734158407611 : Int) = (1 : Int) * 1099511627776 * (734158407611 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) / q11EdgeS001G028082P08LogDown) = N3.frac (1) (734158407611) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24507214656143322054406669423296627600515689301398901733236491325136569688499586176059121191858037211690675279206802576707158322128298840 : Int) * 1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 - (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351) * (97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472 : Int) = (-39565217310726688962116170308067758613318286492613716789557484770100206720943048683650779710363323801876149343645310528573884714988810699676609496958878941465105 : Int) * 60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 * 1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) = N3.frac (-39565217310726688962116170308067758613318286492613716789557484770100206720943048683650779710363323801876149343645310528573884714988810699676609496958878941465105) (97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G028082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39565217310726688962116170308067758613318286492613716789557484770100206720943048683650779710363323801876149343645310528573884714988810699676609496958878941465105 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472) * (46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000 : Int) = (13511008661264568807927040571117482728211628856464974493813454660314557894278252243938386797461725064634436557285273411078275855445052205571486480131241390174871068113093267387 : Int) * 97958785739939733110554987967123832410180034505418948249049803964230655286010319567409825482959378303065052784139609213253990719180510915493713716741657405161472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogK : Rat) * L2.lo)) = N3.frac (13511008661264568807927040571117482728211628856464974493813454660314557894278252243938386797461725064634436557285273411078275855445052205571486480131241390174871068113093267387) (46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24507214656143322054406669423296627600515689301398901733236491325136569688499586176059121191858037211690675279206802576707158322128298840 : Int) * 1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 + (2066656096372894259778874650357313243520729028391063685373917934032506184099629832719279363234644007939428855276500970826046786657589584955704345703125 : Int) * 60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351) * (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) = (-13188405664153883373563484767373687486097348996807148805777892407505614959979032110769261823864767287913657373657755605330911735925868518135937804593469901061285 : Int) * 60676957247209879881946246905801753763713789038608071381259719477165712550440415325821332219416295291483928206850046564726584348221905351 * 1272192022596619910526688155417192628703636811758687639598049402132865653065069085291036694583888029909935750443371548224077801547798843058359918399242303963136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) = N3.frac (-13188405664153883373563484767373687486097348996807148805777892407505614959979032110769261823864767287913657373657755605330911735925868518135937804593469901061285) (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734158407611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-13188405664153883373563484767373687486097348996807148805777892407505614959979032110769261823864767287913657373657755605330911735925868518135937804593469901061285 : Int) * 734158407611 + (1 : Int) * 32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824) * (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) = (-13188405664109406693542568437331482050997127603727751150665347989723147710069859041256442054824373080985180516572076286468740792237919235668541783817644424641701 : Int) * 32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 * 734158407611 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) / q11EdgeS001G028082P08LogDown)) = N3.frac (-13188405664109406693542568437331482050997127603727751150665347989723147710069859041256442054824373080985180516572076286468740792237919235668541783817644424641701) (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G028082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-13188405664109406693542568437331482050997127603727751150665347989723147710069859041256442054824373080985180516572076286468740792237919235668541783817644424641701 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824) * (15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000 : Int) = (4503669604362929961882946136731056107182809916971655108073790058012672782911292173659890484849082075951298954390838424692210476852654572312496845087261092240573076240579514391 : Int) * 32652928579979911036851662655707944136726678168472982749683267988076885095336773189136608494319792767688350928046536404417996906393503638497904572247219135053824 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) / q11EdgeS001G028082P08LogDown)) + ((q11EdgeS001G028082P08LogK : Rat) * L2.hi)) = N3.frac (4503669604362929961882946136731056107182809916971655108073790058012672782911292173659890484849082075951298954390838424692210476852654572312496845087261092240573076240579514391) (15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318034412469 : Int) * 46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000 ≤ (13511008661264568807927040571117482728211628856464974493813454660314557894278252243938386797461725064634436557285273411078275855445052205571486480131241390174871068113093267387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11533486464435524211349661584966622934650683179778402568467232273837727686353514535078790003208155622077273845433108149124623579498445337633335386357477007954947283186784141312 rfl
  have hInt115 : (13511008661264568807927040571117482728211628856464974493813454660314557894278252243938386797461725064634436557285273411078275855445052205571486480131241390174871068113093267387 : Int) * 1099511627776 < ((318034412469 : Int)+1) * 46710389013261667781140798553049007611360566380223726391339208585849120753293189796166336766700448180706526176519207579257006988134627778765541895266369536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35176902548826143569791136968082384676709883200445323822871976312011393066939675261087546763492292558629252331086099430132383408636182441132206508908892528045052716813215858687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogK : Rat) * L2.lo))) = N3.frac (318034412469) 1099511627776 := root129_rdn_cert (318034412469 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318034416044 : Int)-1) * 15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000 < (4503669604362929961882946136731056107182809916971655108073790058012672782911292173659890484849082075951298954390838424692210476852654572312496845087261092240573076240579514391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366535352139275377813999660250583597702874143420474830433672482382772074806420500955510676177379807750965220705980762741206281007402664928518518142564032359332453608027324415 rfl
  have hInt119 : (4503669604362929961882946136731056107182809916971655108073790058012672782911292173659890484849082075951298954390838424692210476852654572312496845087261092240573076240579514391 : Int) * 1099511627776 ≤ (318034416044 : Int) * 15570129671087222593713599517683002537120188793407908797113069528616373584431063265388778922233482726902175392173069193085668996044875926255180631755456512000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15203594318947947215899599857432418939417314649987433966679397046233601509624642764433268246056102919151210171467088430344462715037473261326662113612892479640667546391972675584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) / q11EdgeS001G028082P08LogDown)) + ((q11EdgeS001G028082P08LogK : Rat) * L2.hi))) = N3.frac (318034416044) 1099511627776 := root129_rup_cert (318034416044 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G028082P08LogPositive.lo = N3.frac (318034412469) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G028082P08LogPositive.hi = N3.frac (79508604011) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318034412469 : Int) * 1099511627776 = (318034412469 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogK : Rat) * L2.lo))) = q11EdgeS001G028082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318034416044 : Int) * 274877906944 = (79508604011 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G028082P08LogY * q11EdgeS001G028082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G028082P08LogY) * q11EdgeS001G028082P08LogP6) / ((1 : Rat) - (q11EdgeS001G028082P08LogY ^ 2))))) + ((q11EdgeS001G028082P08LogUp - q11EdgeS001G028082P08LogDown) / q11EdgeS001G028082P08LogDown)) + ((q11EdgeS001G028082P08LogK : Rat) * L2.hi))) = q11EdgeS001G028082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G028082P08LogValue : QI := ⟨((318034412469 : Rat) / 1099511627776), ((79508604011 : Rat) / 274877906944)⟩
theorem q11EdgeS001G028082P08LogValue_exact : logI q11EdgeS001G028082P08LogArgument = q11EdgeS001G028082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G028082P08LogArgument q11EdgeS001G028082P08LogK q11EdgeS001G028082P08LogPositive q11EdgeS001G028082P08LogValue q11EdgeS001G028082P08LogK_exact q11EdgeS001G028082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08LogArgument = N3.frac (33570564988715178951856455933285722942254561) (25138462063112790426880581496135014025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25138462063112790426880581496135014025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25138462063112790426880581496135014024999999 rfl
  have hInt7 : (0 : Int) * 25138462063112790426880581496135014025000000 < (33570564988715178951856455933285722942254561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33570564988715178951856455933285722942254560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G028082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P08LogPositive.lo = N3.frac (318034412469) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G028082P08LogPositive.hi = N3.frac (79508604011) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G028082P08LogValue.lo = N3.frac (318034412469) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G028082P08LogValue.hi = N3.frac (79508604011) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318034412469 : Int) * 1099511627776 = (318034412469 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G028082P08LogPositive.lo = q11EdgeS001G028082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79508604011 : Int) * 274877906944 = (79508604011 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G028082P08LogPositive.hi = q11EdgeS001G028082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G028082P08AtanMagnitude : Rat := ((5762639312115445522831 : Rat) / 602123863650000000000)
def q11EdgeS001G028082P08AtanReduced : Rat := ((602123863650000000000 : Rat) / 5762639312115445522831)
def q11EdgeS001G028082P08AtanRatio : Rat := ((602123863650000000000 : Rat) / 5762639312115445522831)
def q11EdgeS001G028082P08AtanDown : Rat := ((114885238097 : Rat) / 1099511627776)
def q11EdgeS001G028082P08AtanUp : Rat := ((57442619049 : Rat) / 549755813888)
def q11EdgeS001G028082P08AtanIndex : Nat := 0
theorem q11EdgeS001G028082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G028082P08AtanArgument = q11EdgeS001G028082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G028082P08AtanArgument = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (0 : Int) * 602123863650000000000 ≤ (5762639312115445522831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5762639312115445522831 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G028082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G028082P08AtanMagnitude = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5762639312115445522831 : Int) * 602123863650000000000 = (5762639312115445522831 : Int) * 602123863650000000000 := rfl
  have hBridge11 : q11EdgeS001G028082P08AtanArgument = q11EdgeS001G028082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G028082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G028082P08AtanMagnitude = q11EdgeS001G028082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G028082P08AtanMagnitude = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt5 : (1 : Int) * 602123863650000000000 < (5762639312115445522831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5160515448465445522830 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (602123863650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 602123863650000000000 * (5762639312115445522831 : Int) = (602123863650000000000 : Int) * 1 * (5762639312115445522831 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G028082P08AtanMagnitude) = N3.frac (602123863650000000000) (5762639312115445522831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G028082P08AtanReduced = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hInt14 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (602123863650000000000 : Int) * 5762639312115445522831 = (602123863650000000000 : Int) * 5762639312115445522831 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G028082P08AtanMagnitude) = q11EdgeS001G028082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G028082P08AtanIndex_exact : atIdx q11EdgeS001G028082P08AtanReduced = q11EdgeS001G028082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G028082P08AtanReduced = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5762639312115445522831 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5762639312115445522830 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (602123863650000000000 : Int) * 8 < (1 : Int) * 5762639312115445522831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945648402915445522830 rfl
  have hBridge13 : q11EdgeS001G028082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G028082P08AtanIndex]
theorem q11EdgeS001G028082P08AtanRatio_exact : (q11EdgeS001G028082P08AtanReduced - (q11EdgeS001G028082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G028082P08AtanReduced * ((q11EdgeS001G028082P08AtanIndex : Rat) / 4)) = q11EdgeS001G028082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G028082P08AtanReduced = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G028082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G028082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G028082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((602123863650000000000 : Int) * 1 - (0 : Int) * 5762639312115445522831) * (5762639312115445522831 : Int) = (602123863650000000000 : Int) * 5762639312115445522831 * 1 := rfl
  have hBridge16 : (q11EdgeS001G028082P08AtanReduced - ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (602123863650000000000) (5762639312115445522831) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (602123863650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5762639312115445522831 * 1 := rfl
  have hBridge22 : (q11EdgeS001G028082P08AtanReduced * ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G028082P08AtanReduced * ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (602123863650000000000 : Int) * 1 * (5762639312115445522831 : Int) = (602123863650000000000 : Int) * 5762639312115445522831 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P08AtanReduced - ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P08AtanReduced * ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (602123863650000000000) (5762639312115445522831) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G028082P08AtanRatio = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hInt35 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5762639312115445522831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (602123863650000000000 : Int) * 5762639312115445522831 = (602123863650000000000 : Int) * 5762639312115445522831 := rfl
  have hBridge38 : ((q11EdgeS001G028082P08AtanReduced - ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G028082P08AtanReduced * ((q11EdgeS001G028082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G028082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G028082P08AtanDown_exact : rdn q11EdgeS001G028082P08AtanRatio = q11EdgeS001G028082P08AtanDown := by
  have hBridge1 : q11EdgeS001G028082P08AtanRatio = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hInt2 : 0 < (5762639312115445522831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114885238097 : Int) * 5762639312115445522831 ≤ (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5070521100727915507393 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 < ((114885238097 : Int)+1) * 5762639312115445522831 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692118211387530015437 rfl
  have hBridge5 : (rdn q11EdgeS001G028082P08AtanRatio) = N3.frac (114885238097) 1099511627776 := root129_rdn_cert (114885238097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114885238097 : Int) * 1099511627776 = (114885238097 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G028082P08AtanRatio) = q11EdgeS001G028082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G028082P08AtanUp_exact : rup q11EdgeS001G028082P08AtanRatio = q11EdgeS001G028082P08AtanUp := by
  have hBridge1 : q11EdgeS001G028082P08AtanRatio = N3.frac (602123863650000000000) (5762639312115445522831) := rfl
  have hInt2 : 0 < (5762639312115445522831 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114885238098 : Int)-1) * 5762639312115445522831 < (602123863650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5070521100727915507392 rfl
  have hInt4 : (602123863650000000000 : Int) * 1099511627776 ≤ (114885238098 : Int) * 5762639312115445522831 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692118211387530015438 rfl
  have hBridge5 : (rup q11EdgeS001G028082P08AtanRatio) = N3.frac (114885238098) 1099511627776 := root129_rup_cert (114885238098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G028082P08AtanUp = N3.frac (57442619049) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114885238098 : Int) * 549755813888 = (57442619049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G028082P08AtanRatio) = q11EdgeS001G028082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G028082P08AtanH0 : Rat := ((1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G028082P08AtanH1 : Rat := ((350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G028082P08AtanH2 : Rat := ((173565274348891765934087471486873525379141079372507735935240818989007276659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G028082P08AtanH3 : Rat := ((143471013367074768312707592130417454947812766434559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G028082P08AtanH4 : Rat := ((13179396454367481500135255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G028082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G028082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G028082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G028082P08AtanP1 : Rat := ((13198617932604380181409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G028082P08AtanP2 : Rat := ((174203515330865922824545756256055975749225281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G028082P08AtanP3 : Rat := ((2299245641368689034277531967369436742963538136192514172021989000929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G028082P08AtanP4 : Rat := ((30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G028082P08AtanP5 : Rat := ((400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G028082P08AtanP6 : Rat := ((5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G028082P08AtanH6_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 6 0 = q11EdgeS001G028082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G028082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G028082P08AtanH5_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 5 1 = q11EdgeS001G028082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13198617932604380181409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH6)) = q11EdgeS001G028082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 5 0 q11EdgeS001G028082P08AtanH6 q11EdgeS001G028082P08AtanH5 q11EdgeS001G028082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d007bc7cfaa235bd : q11EdgeS001G028082P08AtanH4 = N3.frac (13179396454367481500135255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanH4_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 4 2 = q11EdgeS001G028082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH4 = N3.frac (13179396454367481500135255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d007bc7cfaa235bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13198617932604380181409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13198617932604380181409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH5) = N3.frac (-13198617932604380181409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13198617932604380181409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13179396454367481500135255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH5)) = N3.frac (13179396454367481500135255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13179396454367481500135255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13179396454367481500135255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH5)) = q11EdgeS001G028082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 4 1 q11EdgeS001G028082P08AtanH5 q11EdgeS001G028082P08AtanH4 q11EdgeS001G028082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_87a9e55524a96081 : q11EdgeS001G028082P08AtanH3 = N3.frac (143471013367074768312707592130417454947812766434559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanH3_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 3 3 = q11EdgeS001G028082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH3 = N3.frac (143471013367074768312707592130417454947812766434559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87a9e55524a96081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH4 = N3.frac (13179396454367481500135255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d007bc7cfaa235bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13198617932604380181409 : Int) * (13179396454367481500135255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-173949818383517227065315186927794856874936474295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH4) = N3.frac (-173949818383517227065315186927794856874936474295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-173949818383517227065315186927794856874936474295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143471013367074768312707592130417454947812766434559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH4)) = N3.frac (143471013367074768312707592130417454947812766434559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143471013367074768312707592130417454947812766434559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143471013367074768312707592130417454947812766434559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH4)) = q11EdgeS001G028082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 3 2 q11EdgeS001G028082P08AtanH4 q11EdgeS001G028082P08AtanH3 q11EdgeS001G028082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3a04b108770f7d43 : q11EdgeS001G028082P08AtanH2 = N3.frac (173565274348891765934087471486873525379141079372507735935240818989007276659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanH2_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 2 4 = q11EdgeS001G028082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH2 = N3.frac (173565274348891765934087471486873525379141079372507735935240818989007276659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a04b108770f7d43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH3 = N3.frac (143471013367074768312707592130417454947812766434559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_87a9e55524a96081
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13198617932604380181409 : Int) * (143471013367074768312707592130417454947812766434559 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-270517012833656538931796217335081537555965283635708183759638987792416233 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH3) = N3.frac (-270517012833656538931796217335081537555965283635708183759638987792416233) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-270517012833656538931796217335081537555965283635708183759638987792416233 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173565274348891765934087471486873525379141079372507735935240818989007276659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH3)) = N3.frac (173565274348891765934087471486873525379141079372507735935240818989007276659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173565274348891765934087471486873525379141079372507735935240818989007276659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173565274348891765934087471486873525379141079372507735935240818989007276659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH3)) = q11EdgeS001G028082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 2 3 q11EdgeS001G028082P08AtanH3 q11EdgeS001G028082P08AtanH2 q11EdgeS001G028082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73aeb404e53eba36 : q11EdgeS001G028082P08AtanH1 = N3.frac (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanH1_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 1 5 = q11EdgeS001G028082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH1 = N3.frac (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73aeb404e53eba36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH2 = N3.frac (173565274348891765934087471486873525379141079372507735935240818989007276659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3a04b108770f7d43
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-13198617932604380181409 : Int) * (173565274348891765934087471486873525379141079372507735935240818989007276659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-2290821742498681898182079691076537767039299285194700562379350557578474267046640399031987471432531 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH2) = N3.frac (-2290821742498681898182079691076537767039299285194700562379350557578474267046640399031987471432531) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-2290821742498681898182079691076537767039299285194700562379350557578474267046640399031987471432531 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH2)) = N3.frac (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH2)) = q11EdgeS001G028082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 1 4 q11EdgeS001G028082P08AtanH2 q11EdgeS001G028082P08AtanH1 q11EdgeS001G028082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_356fbab3630b939e : q11EdgeS001G028082P08AtanH0 = N3.frac (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanH0_exact : hsum (-q11EdgeS001G028082P08AtanDown ^ 2) 0 6 = q11EdgeS001G028082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge8 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (-13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G028082P08AtanH0 = N3.frac (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_356fbab3630b939e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G028082P08AtanH1 = N3.frac (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73aeb404e53eba36
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-13198617932604380181409 : Int) * (350147039184451481696996501826899561142406946903653006478882514733087780486759050354756756873102509 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-4621456990428229912972070837473976896601682691723196845470422573177881839844599398560892097939375478286625589982073055181 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH1) = N3.frac (-4621456990428229912972070837473976896601682691723196845470422573177881839844599398560892097939375478286625589982073055181) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-4621456990428229912972070837473976896601682691723196845470422573177881839844599398560892097939375478286625589982073055181 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH1)) = N3.frac (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G028082P08AtanDown ^ 2)) * q11EdgeS001G028082P08AtanH1)) = q11EdgeS001G028082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G028082P08AtanDown ^ 2) 0 5 q11EdgeS001G028082P08AtanH1 q11EdgeS001G028082P08AtanH0 q11EdgeS001G028082P08AtanH1_exact hBridge33
theorem q11EdgeS001G028082P08AtanP0_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G028082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G028082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d89f76860b8e646 : q11EdgeS001G028082P08AtanP1 = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP1_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G028082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP1 = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d89f76860b8e646
  have hBridge2 : q11EdgeS001G028082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP0 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13198617932604380181409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13198617932604380181409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP0 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 0 q11EdgeS001G028082P08AtanP0 q11EdgeS001G028082P08AtanP1 q11EdgeS001G028082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e858f6d863e58991 : q11EdgeS001G028082P08AtanP2 = N3.frac (174203515330865922824545756256055975749225281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP2_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G028082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP2 = N3.frac (174203515330865922824545756256055975749225281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e858f6d863e58991
  have hBridge2 : q11EdgeS001G028082P08AtanP1 = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d89f76860b8e646
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13198617932604380181409 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (174203515330865922824545756256055975749225281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP1 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (174203515330865922824545756256055975749225281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174203515330865922824545756256055975749225281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (174203515330865922824545756256055975749225281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP1 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 1 q11EdgeS001G028082P08AtanP1 q11EdgeS001G028082P08AtanP2 q11EdgeS001G028082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_330a0daeb8c370b6 : q11EdgeS001G028082P08AtanP3 = N3.frac (2299245641368689034277531967369436742963538136192514172021989000929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP3_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G028082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP3 = N3.frac (2299245641368689034277531967369436742963538136192514172021989000929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_330a0daeb8c370b6
  have hBridge2 : q11EdgeS001G028082P08AtanP2 = N3.frac (174203515330865922824545756256055975749225281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e858f6d863e58991
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174203515330865922824545756256055975749225281 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2299245641368689034277531967369436742963538136192514172021989000929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP2 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (2299245641368689034277531967369436742963538136192514172021989000929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2299245641368689034277531967369436742963538136192514172021989000929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2299245641368689034277531967369436742963538136192514172021989000929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP2 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 2 q11EdgeS001G028082P08AtanP2 q11EdgeS001G028082P08AtanP3 q11EdgeS001G028082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a66dd6ac8fe0061b : q11EdgeS001G028082P08AtanP4 = N3.frac (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP4_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G028082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP4 = N3.frac (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a66dd6ac8fe0061b
  have hBridge2 : q11EdgeS001G028082P08AtanP3 = N3.frac (2299245641368689034277531967369436742963538136192514172021989000929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_330a0daeb8c370b6
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2299245641368689034277531967369436742963538136192514172021989000929 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP3 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP3 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 3 q11EdgeS001G028082P08AtanP3 q11EdgeS001G028082P08AtanP4 q11EdgeS001G028082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51d6ad4b63b92209 : q11EdgeS001G028082P08AtanP5 = N3.frac (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP5_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G028082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP5 = N3.frac (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51d6ad4b63b92209
  have hBridge2 : q11EdgeS001G028082P08AtanP4 = N3.frac (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a66dd6ac8fe0061b
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30346864753631238608981456922814650454109766113750829038038078189802717203546471689528961 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP4 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP4 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 4 q11EdgeS001G028082P08AtanP4 q11EdgeS001G028082P08AtanP5 q11EdgeS001G028082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2ff364c9454fd832 : q11EdgeS001G028082P08AtanP6 = N3.frac (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanP6_exact : (q11EdgeS001G028082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G028082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G028082P08AtanP6 = N3.frac (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ff364c9454fd832
  have hBridge2 : q11EdgeS001G028082P08AtanP5 = N3.frac (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_51d6ad4b63b92209
  have hBridge3 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114885238097 : Int) * (114885238097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13198617932604380181409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G028082P08AtanDown ^ 2) = (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanDown) := pow_two q11EdgeS001G028082P08AtanDown
  have hBridge10 : (q11EdgeS001G028082P08AtanDown ^ 2) = N3.frac (13198617932604380181409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400536673335597071644867429678932563147652939477615428594742975878181841482856047794147823025808048174939286049 : Int) * (13198617932604380181409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G028082P08AtanP5 * (q11EdgeS001G028082P08AtanDown ^ 2)) = N3.frac (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G028082P08AtanP5 * (q11EdgeS001G028082P08AtanDown ^ 2)) = q11EdgeS001G028082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G028082P08AtanDown ^ 2) 5 q11EdgeS001G028082P08AtanP5 q11EdgeS001G028082P08AtanP6 q11EdgeS001G028082P08AtanP5_exact hBridge19
def q11EdgeS001G028082P08AtanSeries : QI := ⟨((2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Rat) / (6435 * 2 ^ 520)), ((2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G028082P08AtanShifted : QI := ⟨((2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Rat) / (6435 * 2 ^ 520)), ((2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G028082P08AtanPositive : QI := ⟨((617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Rat) / (122737884521484375 * 2 ^ 520)), ((617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G028082P08AtanValue : QI := ⟨((1612638962435 : Rat) / 1099511627776), ((1612638962437 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f17d99a78b07b9f6 : q11EdgeS001G028082P08AtanSeries.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_24db6d489c86dd6e : q11EdgeS001G028082P08AtanSeries.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanSeries_exact : atser q11EdgeS001G028082P08AtanRatio = q11EdgeS001G028082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G028082P08AtanRatio q11EdgeS001G028082P08AtanDown q11EdgeS001G028082P08AtanUp q11EdgeS001G028082P08AtanH0 q11EdgeS001G028082P08AtanP6 q11EdgeS001G028082P08AtanSeries
    q11EdgeS001G028082P08AtanDown_exact q11EdgeS001G028082P08AtanUp_exact q11EdgeS001G028082P08AtanH0_exact q11EdgeS001G028082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08AtanDown = N3.frac (114885238097) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G028082P08AtanUp = N3.frac (57442619049) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G028082P08AtanH0 = N3.frac (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_356fbab3630b939e
  have hBridge7 : q11EdgeS001G028082P08AtanP6 = N3.frac (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_2ff364c9454fd832
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114885238097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114885238097 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G028082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (114885238097 : Int) * (1273592232662591521966707919304016900896602684758742442005705958914442691058491791943113557775728851082485444536527936165939 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (146316946887931647266198845016497444188018252216917558452124743322457448214316242471104787364573374784323596482115899760115919316578083 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) = N3.frac (146316946887931647266198845016497444188018252216917558452124743322457448214316242471104787364573374784323596482115899760115919316578083) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114885238097 : Int) * (5286530519352914191030161524421162477752443263842421540064493512785642346257389355430986721376452439000573829302390847737855562863041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) = N3.frac (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat)) = N3.frac (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((146316946887931647266198845016497444188018252216917558452124743322457448214316242471104787364573374784323596482115899760115919316578083 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) - ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat))) = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((146316946887931647266198845016497444188018252216917558452124743322457448214316242471104787364573374784323596482115899760115919316578083 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (607344317422916613207310248441493731362111909790020389719350761952090434672865892944322269536979138023777293099032207953717210179716416286472977 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2299522354220338754018474087964837005753554350470654527140178574755159153183528684397846088765891717772848822634099749336231674819813922922346124927326526551519 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) + ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat))) = N3.frac (2299522354220338754018474087964837005753554350470654527140178574755159153183528684397846088765891717772848822634099749336231674819813922922346124927326526551519) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57442619049 : Int) * 1099511627776 - (114885238097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G028082P08AtanUp - q11EdgeS001G028082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2299522354220338754018474087964837005753554350470654527140178574755159153183528684397846088765891717772848822634099749336231674819813922922346124927326526551519 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) + ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P08AtanUp - q11EdgeS001G028082P08AtanDown)) = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G028082P08AtanSeries.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f17d99a78b07b9f6
  have hBridge52 : q11EdgeS001G028082P08AtanSeries.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24db6d489c86dd6e
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) - ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat))) = q11EdgeS001G028082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanH0) + ((q11EdgeS001G028082P08AtanDown * q11EdgeS001G028082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G028082P08AtanUp - q11EdgeS001G028082P08AtanDown)) = q11EdgeS001G028082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4cebfaa078cf99dd : q11EdgeS001G028082P08AtanShifted.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ed0a71ed1de4802 : q11EdgeS001G028082P08AtanShifted.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanShifted_exact : atanS q11EdgeS001G028082P08AtanReduced = q11EdgeS001G028082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G028082P08AtanReduced q11EdgeS001G028082P08AtanRatio q11EdgeS001G028082P08AtanIndex q11EdgeS001G028082P08AtanSeries q11EdgeS001G028082P08AtanShifted
    q11EdgeS001G028082P08AtanIndex_exact q11EdgeS001G028082P08AtanRatio_exact q11EdgeS001G028082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08AtanSeries.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f17d99a78b07b9f6
  have hBridge5 : q11EdgeS001G028082P08AtanSeries.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_24db6d489c86dd6e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G028082P08AtanSeries.lo) = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G028082P08AtanSeries.hi) = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G028082P08AtanShifted.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cebfaa078cf99dd
  have hBridge17 : q11EdgeS001G028082P08AtanShifted.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed0a71ed1de4802
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G028082P08AtanSeries.lo) = q11EdgeS001G028082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G028082P08AtanSeries.hi) = q11EdgeS001G028082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G028082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_05dbacf903ffbf9d : q11EdgeS001G028082P08AtanPositive.lo = N3.frac (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_941a6b313746b960 : q11EdgeS001G028082P08AtanPositive.hi = N3.frac (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G028082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G028082P08AtanPositive_exact : atanP q11EdgeS001G028082P08AtanMagnitude = q11EdgeS001G028082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G028082P08AtanMagnitude q11EdgeS001G028082P08AtanReduced q11EdgeS001G028082P08AtanShifted q11EdgeS001G028082P08AtanPositive
    q11EdgeS001G028082P08AtanReduced_exact q11EdgeS001G028082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08AtanMagnitude = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (1 : Int) * 602123863650000000000 < (5762639312115445522831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5160515448465445522830 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G028082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G028082P08AtanShifted.lo = N3.frac (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cebfaa078cf99dd
  have hBridge24 : q11EdgeS001G028082P08AtanShifted.hi = N3.frac (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ed0a71ed1de4802
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2299522354240427205939757497973777583927273375648146756188227664110937828218717951537151280531365887546062393468513235637997926438146130645842345043272503834079 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P08AtanShifted.hi) = N3.frac (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2299522354219737483144225400517761768607597271676606036349486454569336995929196114867519951531876838726007213287456209816063632933939742884268205675202918304289 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P08AtanShifted.lo) = N3.frac (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G028082P08AtanPositive.lo = N3.frac (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dbacf903ffbf9d
  have hBridge46 : q11EdgeS001G028082P08AtanPositive.hi = N3.frac (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_941a6b313746b960
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G028082P08AtanShifted.hi) = q11EdgeS001G028082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G028082P08AtanShifted.lo) = q11EdgeS001G028082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G028082P08AtanValue_exact : atanI q11EdgeS001G028082P08AtanArgument = q11EdgeS001G028082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G028082P08AtanArgument q11EdgeS001G028082P08AtanMagnitude q11EdgeS001G028082P08AtanPositive q11EdgeS001G028082P08AtanValue
    q11EdgeS001G028082P08AtanMagnitude_exact q11EdgeS001G028082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08AtanArgument = N3.frac (5762639312115445522831) (602123863650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (602123863650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602123863649999999999 rfl
  have hInt7 : (0 : Int) * 602123863650000000000 ≤ (5762639312115445522831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5762639312115445522831 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G028082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G028082P08AtanPositive.lo = N3.frac (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05dbacf903ffbf9d
  have hBridge10 : q11EdgeS001G028082P08AtanPositive.hi = N3.frac (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_941a6b313746b960
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1612638962435 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 275402716471718399555728247616546192128145262298486947866211821978824292520382420317236698547396693865678211749644471067597462758071006784686812009363989348587535535676850176 rfl
  have hInt13 : (617893605485477310853290702366173437489758779780463657189286909814437041291189879117957951514200509158277510617653044056966017622898694453144335154831951440711526685252999901 : Int) * 1099511627776 < ((1612638962435 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 145882654764515059114969266365165818762136569027255490540287777095148127076899194896240162334947171159640904497572510071288798159384443301276569491388701851412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G028082P08AtanPositive.lo) = N3.frac (1612638962435) 1099511627776 := root129_rdn_cert (1612638962435 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1612638962437 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 288012282952483054756653022798593212955852528831422636687411592001473829857581600372806370416058586317283146928418249632182103719650467304350570318214462563696921888300204031 rfl
  have hInt17 : (617893605485871936000270406838016527530145884445776665177674270385967502756322692906739666048242845442124878064556238026218252042029340892987443128884667257917428492659107107 : Int) * 1099511627776 ≤ (1612638962437 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 133273088283750403914044491183118797934429302494319801719088007072498589739700014840670490466285278708035969318798731506704157197804982781612811182538228636303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G028082P08AtanPositive.hi) = N3.frac (1612638962437) 1099511627776 := root129_rup_cert (1612638962437 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G028082P08AtanValue.lo = N3.frac (1612638962435) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G028082P08AtanValue.hi = N3.frac (1612638962437) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1612638962435 : Int) * 1099511627776 = (1612638962435 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G028082P08AtanPositive.lo) = q11EdgeS001G028082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1612638962437 : Int) * 1099511627776 = (1612638962437 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G028082P08AtanPositive.hi) = q11EdgeS001G028082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G028082P08 : EV := ⟨⟨((-443645307871 : Rat) / 549755813888), ((-443645306843 : Rat) / 549755813888)⟩, ⟨((318034412469 : Rat) / 2199023255552), ((79508604011 : Rat) / 549755813888)⟩, ⟨((1612638962435 : Rat) / 1099511627776), ((1612638962437 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G028082P08AtU_exact : edge q11EdgeS001G028082P08U q11EdgeS001G028082Y = q11EdgeS001G028082P08 := by
  refine q11Edge082_exact q11EdgeS001G028082P08U q11EdgeS001G028082Y q11EdgeS001G028082P08LogArgument q11EdgeS001G028082P08AtanArgument q11EdgeS001G028082P08LogValue q11EdgeS001G028082P08AtanValue q11EdgeS001G028082P08
    q11EdgeS001G028082P08LogArgument_exact q11EdgeS001G028082P08AtanArgument_exact q11EdgeS001G028082P08LogValue_exact q11EdgeS001G028082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G028082P08U = N3.frac (5762639312115445522831) (5013827087476470845000) := rfl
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
  have hInt18 : (0 : Int) * 5013827087476470845000 ≤ (5762639312115445522831 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5762639312115445522831 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G028082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002765417495294169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002765417495294168 rfl
  have hInt22 : (0 : Int) * 1002765417495294169 ≤ (120424772730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120424772730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G028082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G028082P08LogValue.lo = N3.frac (318034412469) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G028082P08LogValue.hi = N3.frac (79508604011) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318034412469 : Int) * (2199023255552 : Int) = (318034412469 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) = N3.frac (318034412469) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79508604011 : Int) * (549755813888 : Int) = (79508604011 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) = N3.frac (79508604011) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G028082P08AtanValue.lo = N3.frac (1612638962435) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G028082P08AtanValue.hi = N3.frac (1612638962437) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318034412469 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880988843083 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880988843083) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5762639312115445522831 : Int) * (-1880988843083 : Int) * (11025522364677311205771512381440000 : Int) = (-10839460252800646819324994752927973 : Int) * 5013827087476470845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10839460252800646819324994752927973) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (120424772730000000 : Int) * (1612638962435 : Int) * (8613689347404149379508994048 : Int) = (1517200629271702206230859375 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.lo) = N3.frac (1517200629271702206230859375) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11025522364677311205771512381440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10839460252800646819324994752927973 : Int) * 8613689347404149379508994048 + (1517200629271702206230859375 : Int) * 11025522364677311205771512381440000) * (11025522364677311205771512381440000 : Int) = (-8897443447332867995349494752927973 : Int) * 11025522364677311205771512381440000 * 8613689347404149379508994048 := rfl
  have hBridge57 : ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.lo)) = N3.frac (-8897443447332867995349494752927973) (11025522364677311205771512381440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79508604011 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470247209877 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470247209877) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013827087476470845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5762639312115445522831 : Int) * (-470247209877 : Int) * (2756380591169327801442878095360000 : Int) = (-2709865058049802819628069252201787 : Int) * 5013827087476470845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2709865058049802819628069252201787) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002765417495294169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (120424772730000000 : Int) * (1612638962437 : Int) * (8613689347404149379508994048 : Int) = (1517200629273583843304765625 : Int) * 1002765417495294169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.hi) = N3.frac (1517200629273583843304765625) (8613689347404149379508994048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8613689347404149379508994048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2756380591169327801442878095360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2709865058049802819628069252201787 : Int) * 8613689347404149379508994048 + (1517200629273583843304765625 : Int) * 2756380591169327801442878095360000) * (2756380591169327801442878095360000 : Int) = (-2224360856682255989770544252201787 : Int) * 2756380591169327801442878095360000 * 8613689347404149379508994048 := rfl
  have hBridge77 : ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.hi)) = N3.frac (-2224360856682255989770544252201787) (2756380591169327801442878095360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11025522364677311205771512381440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-887290615742 : Int) * 11025522364677311205771512381440000 ≤ (-8897443447332867995349494752927973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9856715632704711279467837314301952 rfl
  have hInt80 : (-8897443447332867995349494752927973 : Int) * 1099511627776 < ((-887290615742 : Int)+1) * 11025522364677311205771512381440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1168806731972599926303675067138047 rfl
  have hBridge81 : (rdn ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.lo))) = N3.frac (-887290615742) 1099511627776 := root129_rdn_cert (-887290615742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2756380591169327801442878095360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-887290613686 : Int)-1) * 2756380591169327801442878095360000 < (-2224360856682255989770544252201787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1643587744984673831676610806284287 rfl
  have hInt84 : (-2224360856682255989770544252201787 : Int) * 1099511627776 ≤ (-887290613686 : Int) * 2756380591169327801442878095360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112792846184653969766267289075712 rfl
  have hBridge85 : (rup ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.hi))) = N3.frac (-887290613686) 1099511627776 := root129_rup_cert (-887290613686 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G028082P08.g.lo = N3.frac (-443645307871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-887290615742 : Int) * 549755813888 = (-443645307871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.lo))) = q11EdgeS001G028082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G028082P08.g.hi = N3.frac (-443645306843) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-887290613686 : Int) * 549755813888 = (-443645306843 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G028082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G028082Y * q11EdgeS001G028082P08AtanValue.hi))) = q11EdgeS001G028082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G028082P08.l.lo = N3.frac (318034412469) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318034412469 : Int) * 2199023255552 = (318034412469 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.lo) = q11EdgeS001G028082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G028082P08.l.hi = N3.frac (79508604011) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79508604011 : Int) * 549755813888 = (79508604011 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G028082P08LogValue.hi) = q11EdgeS001G028082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G028082P08.a.lo = N3.frac (1612638962435) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1612638962435 : Int) * 1099511627776 = (1612638962435 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G028082P08AtanValue.lo = q11EdgeS001G028082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G028082P08.a.hi = N3.frac (1612638962437) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1612638962437 : Int) * 1099511627776 = (1612638962437 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G028082P08AtanValue.hi = q11EdgeS001G028082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G028082P08_exact : edge (q11EdgeS001G028082X - pinnedEdge 8) q11EdgeS001G028082Y = q11EdgeS001G028082P08 := by
  rw [q11EdgeS001G028082P08U_exact]
  exact q11EdgeS001G028082P08AtU_exact

end Li2Lean.P0.Q11Data
end
