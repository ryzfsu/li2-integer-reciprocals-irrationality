/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082P07U : Rat := ((12490256611961632307 : Rat) / 9783987031868230625)
def q11EdgeS001G016082P07LogArgument : Rat := ((156946865030699986973071263910366142249 : Rat) / 95726402239765709311587873168187890625)
def q11EdgeS001G016082P07AtanArgument : Rat := ((12490256611961632307 : Rat) / 969718927343750000)
theorem q11EdgeS001G016082P07U_exact : q11EdgeS001G016082X - pinnedEdge 7 = q11EdgeS001G016082P07U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (36 : Int) * 78271896254945845000) * (9783987031868230625 : Int) = (12490256611961632307 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 7) = N3.frac (12490256611961632307) (9783987031868230625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P07U = N3.frac (12490256611961632307) (9783987031868230625) := rfl
  have hInt9 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12490256611961632307 : Int) * 9783987031868230625 = (12490256611961632307 : Int) * 9783987031868230625 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 7) = q11EdgeS001G016082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P07LogArgument_exact : q11EdgeS001G016082P07U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P07LogArgument := by
  have hBridge1 : q11EdgeS001G016082P07U = N3.frac (12490256611961632307) (9783987031868230625) := rfl
  have hInt2 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12490256611961632307 : Int) * (12490256611961632307 : Int) * (95726402239765709311587873168187890625 : Int) = (156006510232651273881640599847866142249 : Int) * 9783987031868230625 * 9783987031868230625 := rfl
  have hBridge6 : (q11EdgeS001G016082P07U * q11EdgeS001G016082P07U) = N3.frac (156006510232651273881640599847866142249) (95726402239765709311587873168187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07U ^ 2) = (q11EdgeS001G016082P07U * q11EdgeS001G016082P07U) := pow_two q11EdgeS001G016082P07U
  have hBridge8 : (q11EdgeS001G016082P07U ^ 2) = N3.frac (156006510232651273881640599847866142249) (95726402239765709311587873168187890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((156006510232651273881640599847866142249 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 95726402239765709311587873168187890625) * (95726402239765709311587873168187890625 : Int) = (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P07U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P07LogArgument = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := rfl
  have hInt23 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 = (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 := rfl
  have hBridge26 : ((q11EdgeS001G016082P07U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P07AtanArgument_exact : q11EdgeS001G016082P07U / q11EdgeS001G016082Y = q11EdgeS001G016082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P07U = N3.frac (12490256611961632307) (9783987031868230625) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12490256611961632307 : Int) * 15654379250989169 * (969718927343750000 : Int) = (12490256611961632307 : Int) * 9783987031868230625 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P07U / q11EdgeS001G016082Y) = N3.frac (12490256611961632307) (969718927343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P07AtanArgument = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hInt10 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12490256611961632307 : Int) * 969718927343750000 = (12490256611961632307 : Int) * 969718927343750000 := rfl
  have hBridge13 : (q11EdgeS001G016082P07U / q11EdgeS001G016082Y) = q11EdgeS001G016082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P07LogK : Int := 1
def q11EdgeS001G016082P07LogDown : Rat := ((112668043381 : Rat) / 137438953472)
def q11EdgeS001G016082P07LogUp : Rat := ((901344347049 : Rat) / 1099511627776)
def q11EdgeS001G016082P07LogY : Rat := ((-24770910091 : Rat) / 250106996853)
theorem q11EdgeS001G016082P07LogK_exact : logRed q11EdgeS001G016082P07LogArgument = q11EdgeS001G016082P07LogK := by
  have hBridge1 : q11EdgeS001G016082P07LogArgument = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := rfl
  have hInt2 : (95726402239765709311587873168187890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (30452820864343919301300378273654263999 : Int) * 156946865030699986973071263910366142249 + (-49928490512253136574102693798391590166 : Int) * 95726402239765709311587873168187890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P07LogArgument.num = (156946865030699986973071263910366142249 : Int) ∧ q11EdgeS001G016082P07LogArgument.den = (95726402239765709311587873168187890625 : Nat) := N3.canonical hInt2 (30452820864343919301300378273654263999) (-49928490512253136574102693798391590166) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 156946865030699986973071263910366142249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (156946865030699986973071263910366142249 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 156946865030699986973071263910366142249 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 95726402239765709311587873168187890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (95726402239765709311587873168187890625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 95726402239765709311587873168187890625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (156946865030699986973071263910366142249 : Int) * 1 * (95726402239765709311587873168187890625 : Int) = (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P07LogArgument / pow2z (0 : Int)) = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (95726402239765709311587873168187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95726402239765709311587873168187890624 rfl
  have hInt41 : (4 : Int) * 95726402239765709311587873168187890625 < (156946865030699986973071263910366142249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87934986133037123672862299058346864246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 156946865030699986973071263910366142249 : Int) - (Nat.log2 95726402239765709311587873168187890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G016082P07LogDown_exact : rdn (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK) = q11EdgeS001G016082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogArgument = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := rfl
  have hInt10 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191452804479531418623175746336375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156946865030699986973071263910366142249 : Int) * 1 * (191452804479531418623175746336375781250 : Int) = (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK) = N3.frac (156946865030699986973071263910366142249) (191452804479531418623175746336375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (191452804479531418623175746336375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (901344347048 : Int) * 191452804479531418623175746336375781250 ≤ (156946865030699986973071263910366142249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133458889556090218425653302813424258224 rfl
  have hInt18 : (156946865030699986973071263910366142249 : Int) * 1099511627776 < ((901344347048 : Int)+1) * 191452804479531418623175746336375781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57993914923441200197522443522951523025 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK)) = N3.frac (901344347048) 1099511627776 := root129_rdn_cert (901344347048 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P07LogDown = N3.frac (112668043381) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901344347048 : Int) * 137438953472 = (112668043381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK)) = q11EdgeS001G016082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P07LogUp_exact : rup (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK) = q11EdgeS001G016082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G016082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogArgument = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := rfl
  have hInt10 : (95726402239765709311587873168187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (191452804479531418623175746336375781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (156946865030699986973071263910366142249 : Int) * 1 * (191452804479531418623175746336375781250 : Int) = (156946865030699986973071263910366142249 : Int) * 95726402239765709311587873168187890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK) = N3.frac (156946865030699986973071263910366142249) (191452804479531418623175746336375781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (191452804479531418623175746336375781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((901344347049 : Int)-1) * 191452804479531418623175746336375781250 < (156946865030699986973071263910366142249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133458889556090218425653302813424258223 rfl
  have hInt18 : (156946865030699986973071263910366142249 : Int) * 1099511627776 ≤ (901344347049 : Int) * 191452804479531418623175746336375781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57993914923441200197522443522951523026 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK)) = N3.frac (901344347049) 1099511627776 := root129_rup_cert (901344347049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P07LogUp = N3.frac (901344347049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (901344347049 : Int) * 1099511627776 = (901344347049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P07LogArgument / pow2z q11EdgeS001G016082P07LogK)) = q11EdgeS001G016082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P07LogY_exact : logCoordinate q11EdgeS001G016082P07LogDown = q11EdgeS001G016082P07LogY := by
  have hBridge1 : q11EdgeS001G016082P07LogDown = N3.frac (112668043381) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((112668043381 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-24770910091 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P07LogDown - (1 : Rat)) = N3.frac (-24770910091) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((112668043381 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (250106996853 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P07LogDown + (1 : Rat)) = N3.frac (250106996853) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-24770910091 : Int) * 137438953472 * (250106996853 : Int) = (-24770910091 : Int) * 137438953472 * (250106996853 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P07LogDown - (1 : Rat)) / (q11EdgeS001G016082P07LogDown + (1 : Rat))) = N3.frac (-24770910091) (250106996853) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P07LogDown = ((q11EdgeS001G016082P07LogDown - (1 : Rat)) / (q11EdgeS001G016082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P07LogDown = N3.frac (-24770910091) (250106996853) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt23 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-24770910091 : Int) * 250106996853 = (-24770910091 : Int) * 250106996853 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P07LogDown = q11EdgeS001G016082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P07LogH0 : Rat := ((52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164 : Rat) / 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695)
def q11EdgeS001G016082P07LogH1 : Rat := ((282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749 : Rat) / 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855)
def q11EdgeS001G016082P07LogH2 : Rat := ((2711460409352497420677692634579052825746200551660070245565310499658144 : Rat) / 13462252697786520632066852134103085015499794755768007209986176317254095)
def q11EdgeS001G016082P07LogH3 : Rat := ((6196196925711135829629877384164759136731387265 : Rat) / 43042357574260252353246654778718808277899473691)
def q11EdgeS001G016082P07LogH4 : Rat := ((77067887833746635732692 : Rat) / 688088608623092070939699)
def q11EdgeS001G016082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P07LogP1 : Rat := ((613597986736405628281 : Rat) / 62553509874826551903609)
def q11EdgeS001G016082P07LogP2 : Rat := ((376502489326970217326865733495934347014961 : Rat) / 3912941597660022941204241343519891661627224881)
def q11EdgeS001G016082P07LogP3 : Rat := ((231021169452273973035935117494283727332208620841225832111712041 : Rat) / 244768230868845829673942766074601545736359904650327403817930478495529)
def q11EdgeS001G016082P07LogP4 : Rat := ((141754124469405322411781273478837714792345925332163377792868055011981756531157831521 : Rat) / 15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161)
def q11EdgeS001G016082P07LogP5 : Rat := ((86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401 : Rat) / 957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049)
def q11EdgeS001G016082P07LogP6 : Rat := ((53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681 : Rat) / 59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841)
theorem q11EdgeS001G016082P07LogH6_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 6 0 = q11EdgeS001G016082P07LogH6 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P07LogH5_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 5 1 = q11EdgeS001G016082P07LogH5 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62553509874826551903609 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH6)) = q11EdgeS001G016082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 5 0 q11EdgeS001G016082P07LogH6 q11EdgeS001G016082P07LogH5 q11EdgeS001G016082P07LogH6_exact hBridge32
theorem q11EdgeS001G016082P07LogH4_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 4 2 = q11EdgeS001G016082P07LogH4 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH4 = N3.frac (77067887833746635732692) (688088608623092070939699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (1 : Int) * (688088608623092070939699 : Int) = (613597986736405628281 : Int) * 62553509874826551903609 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH5) = N3.frac (613597986736405628281) (688088608623092070939699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 688088608623092070939699 + (613597986736405628281 : Int) * 9) * (688088608623092070939699 : Int) = (77067887833746635732692 : Int) * 9 * 688088608623092070939699 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH5)) = N3.frac (77067887833746635732692) (688088608623092070939699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77067887833746635732692 : Int) * 688088608623092070939699 = (77067887833746635732692 : Int) * 688088608623092070939699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH5)) = q11EdgeS001G016082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 4 1 q11EdgeS001G016082P07LogH5 q11EdgeS001G016082P07LogH4 q11EdgeS001G016082P07LogH5_exact hBridge32
theorem q11EdgeS001G016082P07LogH3_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 3 3 = q11EdgeS001G016082P07LogH3 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH3 = N3.frac (6196196925711135829629877384164759136731387265) (43042357574260252353246654778718808277899473691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH4 = N3.frac (77067887833746635732692) (688088608623092070939699) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (688088608623092070939699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (77067887833746635732692 : Int) * (43042357574260252353246654778718808277899473691 : Int) = (47288700816814064880355272919215097031462452 : Int) * 62553509874826551903609 * 688088608623092070939699 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH4) = N3.frac (47288700816814064880355272919215097031462452) (43042357574260252353246654778718808277899473691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43042357574260252353246654778718808277899473691 + (47288700816814064880355272919215097031462452 : Int) * 7) * (43042357574260252353246654778718808277899473691 : Int) = (6196196925711135829629877384164759136731387265 : Int) * 7 * 43042357574260252353246654778718808277899473691 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH4)) = N3.frac (6196196925711135829629877384164759136731387265) (43042357574260252353246654778718808277899473691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6196196925711135829629877384164759136731387265 : Int) * 43042357574260252353246654778718808277899473691 = (6196196925711135829629877384164759136731387265 : Int) * 43042357574260252353246654778718808277899473691 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH4)) = q11EdgeS001G016082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 3 2 q11EdgeS001G016082P07LogH4 q11EdgeS001G016082P07LogH3 q11EdgeS001G016082P07LogH4_exact hBridge32
theorem q11EdgeS001G016082P07LogH2_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 2 4 = q11EdgeS001G016082P07LogH2 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH2 = N3.frac (2711460409352497420677692634579052825746200551660070245565310499658144) (13462252697786520632066852134103085015499794755768007209986176317254095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH3 = N3.frac (6196196925711135829629877384164759136731387265) (43042357574260252353246654778718808277899473691) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43042357574260252353246654778718808277899473691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2692450539557304126413370426820617003099958951153601441997235263450819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (6196196925711135829629877384164759136731387265 : Int) * (2692450539557304126413370426820617003099958951153601441997235263450819 : Int) = (3801973959038658852864441551687164529248320101293760713615047241465 : Int) * 62553509874826551903609 * 43042357574260252353246654778718808277899473691 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH3) = N3.frac (3801973959038658852864441551687164529248320101293760713615047241465) (2692450539557304126413370426820617003099958951153601441997235263450819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2692450539557304126413370426820617003099958951153601441997235263450819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13462252697786520632066852134103085015499794755768007209986176317254095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2692450539557304126413370426820617003099958951153601441997235263450819 + (3801973959038658852864441551687164529248320101293760713615047241465 : Int) * 5) * (13462252697786520632066852134103085015499794755768007209986176317254095 : Int) = (2711460409352497420677692634579052825746200551660070245565310499658144 : Int) * 5 * 2692450539557304126413370426820617003099958951153601441997235263450819 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH3)) = N3.frac (2711460409352497420677692634579052825746200551660070245565310499658144) (13462252697786520632066852134103085015499794755768007209986176317254095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13462252697786520632066852134103085015499794755768007209986176317254095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13462252697786520632066852134103085015499794755768007209986176317254095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2711460409352497420677692634579052825746200551660070245565310499658144 : Int) * 13462252697786520632066852134103085015499794755768007209986176317254095 = (2711460409352497420677692634579052825746200551660070245565310499658144 : Int) * 13462252697786520632066852134103085015499794755768007209986176317254095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH3)) = q11EdgeS001G016082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 2 3 q11EdgeS001G016082P07LogH3 q11EdgeS001G016082P07LogH2 q11EdgeS001G016082P07LogH3_exact hBridge32
theorem q11EdgeS001G016082P07LogH1_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 1 5 = q11EdgeS001G016082P07LogH1 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH1 = N3.frac (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749) (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH2 = N3.frac (2711460409352497420677692634579052825746200551660070245565310499658144) (13462252697786520632066852134103085015499794755768007209986176317254095) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13462252697786520632066852134103085015499794755768007209986176317254095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (2711460409352497420677692634579052825746200551660070245565310499658144 : Int) * (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) = (1663746648294162687706310267175328977034071147756227289191262780781007279417585568038370464 : Int) * 62553509874826551903609 * 13462252697786520632066852134103085015499794755768007209986176317254095 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH2) = N3.frac (1663746648294162687706310267175328977034071147756227289191262780781007279417585568038370464) (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 + (1663746648294162687706310267175328977034071147756227289191262780781007279417585568038370464 : Int) * 3) * (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) = (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749 : Int) * 3 * 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH2)) = N3.frac (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749) (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749 : Int) * 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 = (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749 : Int) * 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH2)) = q11EdgeS001G016082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 1 4 q11EdgeS001G016082P07LogH2 q11EdgeS001G016082P07LogH1 q11EdgeS001G016082P07LogH2_exact hBridge32
theorem q11EdgeS001G016082P07LogH0_exact : hsum (q11EdgeS001G016082P07LogY ^ 2) 0 6 = q11EdgeS001G016082P07LogH0 := by
  have hBridge1 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt2 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge6 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge8 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P07LogH0 = N3.frac (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164) (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P07LogH1 = N3.frac (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749) (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855) := rfl
  have hInt19 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (613597986736405628281 : Int) * (282367465671093998319812777069792299367207098936859019318892033866465507005762757346038546749 : Int) * (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) = (173260108455644406749360179040401622798399138754243217840848237002157232929445379644729887774593711659141535008469 : Int) * 62553509874826551903609 * 842111157068399506896319400407850911170519083367308376089102313257053499179035515334000528855 := rfl
  have hBridge23 : ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH1) = N3.frac (173260108455644406749360179040401622798399138754243217840848237002157232929445379644729887774593711659141535008469) (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 + (173260108455644406749360179040401622798399138754243217840848237002157232929445379644729887774593711659141535008469 : Int) * 1) * (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) = (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164 : Int) * 1 * 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH1)) = N3.frac (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164) (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164 : Int) * 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 = (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164 : Int) * 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P07LogY ^ 2) * q11EdgeS001G016082P07LogH1)) = q11EdgeS001G016082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 0 5 q11EdgeS001G016082P07LogH1 q11EdgeS001G016082P07LogH0 q11EdgeS001G016082P07LogH1_exact hBridge32
theorem q11EdgeS001G016082P07LogP0_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P07LogP0 := by
  have hBridge1 : q11EdgeS001G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P07LogP1_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P07LogP1 := by
  have hBridge1 : q11EdgeS001G016082P07LogP1 = N3.frac (613597986736405628281) (62553509874826551903609) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (613597986736405628281 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 1 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP0 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (613597986736405628281 : Int) * 62553509874826551903609 = (613597986736405628281 : Int) * 62553509874826551903609 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP0 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 0 q11EdgeS001G016082P07LogP0 q11EdgeS001G016082P07LogP1 q11EdgeS001G016082P07LogP0_exact hBridge19
theorem q11EdgeS001G016082P07LogP2_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P07LogP2 := by
  have hBridge1 : q11EdgeS001G016082P07LogP2 = N3.frac (376502489326970217326865733495934347014961) (3912941597660022941204241343519891661627224881) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP1 = N3.frac (613597986736405628281) (62553509874826551903609) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3912941597660022941204241343519891661627224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (613597986736405628281 : Int) * (613597986736405628281 : Int) * (3912941597660022941204241343519891661627224881 : Int) = (376502489326970217326865733495934347014961 : Int) * 62553509874826551903609 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP1 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (376502489326970217326865733495934347014961) (3912941597660022941204241343519891661627224881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3912941597660022941204241343519891661627224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3912941597660022941204241343519891661627224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (376502489326970217326865733495934347014961 : Int) * 3912941597660022941204241343519891661627224881 = (376502489326970217326865733495934347014961 : Int) * 3912941597660022941204241343519891661627224881 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP1 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 1 q11EdgeS001G016082P07LogP1 q11EdgeS001G016082P07LogP2 q11EdgeS001G016082P07LogP1_exact hBridge19
theorem q11EdgeS001G016082P07LogP3_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P07LogP3 := by
  have hBridge1 : q11EdgeS001G016082P07LogP3 = N3.frac (231021169452273973035935117494283727332208620841225832111712041) (244768230868845829673942766074601545736359904650327403817930478495529) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP2 = N3.frac (376502489326970217326865733495934347014961) (3912941597660022941204241343519891661627224881) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (3912941597660022941204241343519891661627224881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244768230868845829673942766074601545736359904650327403817930478495529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (376502489326970217326865733495934347014961 : Int) * (613597986736405628281 : Int) * (244768230868845829673942766074601545736359904650327403817930478495529 : Int) = (231021169452273973035935117494283727332208620841225832111712041 : Int) * 3912941597660022941204241343519891661627224881 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP2 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (231021169452273973035935117494283727332208620841225832111712041) (244768230868845829673942766074601545736359904650327403817930478495529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244768230868845829673942766074601545736359904650327403817930478495529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244768230868845829673942766074601545736359904650327403817930478495529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (231021169452273973035935117494283727332208620841225832111712041 : Int) * 244768230868845829673942766074601545736359904650327403817930478495529 = (231021169452273973035935117494283727332208620841225832111712041 : Int) * 244768230868845829673942766074601545736359904650327403817930478495529 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP2 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 2 q11EdgeS001G016082P07LogP2 q11EdgeS001G016082P07LogP3 q11EdgeS001G016082P07LogP2_exact hBridge19
theorem q11EdgeS001G016082P07LogP4_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P07LogP4 := by
  have hBridge1 : q11EdgeS001G016082P07LogP4 = N3.frac (141754124469405322411781273478837714792345925332163377792868055011981756531157831521) (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP3 = N3.frac (231021169452273973035935117494283727332208620841225832111712041) (244768230868845829673942766074601545736359904650327403817930478495529) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (244768230868845829673942766074601545736359904650327403817930478495529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231021169452273973035935117494283727332208620841225832111712041 : Int) * (613597986736405628281 : Int) * (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 : Int) = (141754124469405322411781273478837714792345925332163377792868055011981756531157831521 : Int) * 244768230868845829673942766074601545736359904650327403817930478495529 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP3 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (141754124469405322411781273478837714792345925332163377792868055011981756531157831521) (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141754124469405322411781273478837714792345925332163377792868055011981756531157831521 : Int) * 15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 = (141754124469405322411781273478837714792345925332163377792868055011981756531157831521 : Int) * 15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP3 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 3 q11EdgeS001G016082P07LogP3 q11EdgeS001G016082P07LogP4 q11EdgeS001G016082P07LogP3_exact hBridge19
theorem q11EdgeS001G016082P07LogP5_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P07LogP5 := by
  have hBridge1 : q11EdgeS001G016082P07LogP5 = N3.frac (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401) (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP4 = N3.frac (141754124469405322411781273478837714792345925332163377792868055011981756531157831521) (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141754124469405322411781273478837714792345925332163377792868055011981756531157831521 : Int) * (613597986736405628281 : Int) * (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 : Int) = (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401 : Int) * 15311111946698172852660352734688198384918528788496515928892769331946427257800645733345464161 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP4 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401) (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401 : Int) * 957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 = (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401 : Int) * 957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP4 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 4 q11EdgeS001G016082P07LogP4 q11EdgeS001G016082P07LogP5 q11EdgeS001G016082P07LogP4_exact hBridge19
theorem q11EdgeS001G016082P07LogP6_exact : (q11EdgeS001G016082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P07LogP6 := by
  have hBridge1 : q11EdgeS001G016082P07LogP6 = N3.frac (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681) (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841) := rfl
  have hBridge2 : q11EdgeS001G016082P07LogP5 = N3.frac (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401) (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049) := rfl
  have hBridge3 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hInt4 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge8 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge10 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge9.trans hBridge8
  have hInt11 : (957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (86980045386008959540865154292223194309959637918417618230783049559585374808293688070650174779595550845401 : Int) * (613597986736405628281 : Int) * (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 : Int) = (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681 : Int) * 957763792352358945962561998471169660415049982558891116059099592075205730484811491071543032973752742924300236057049 * 62553509874826551903609 := rfl
  have hBridge15 : (q11EdgeS001G016082P07LogP5 * (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681) (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681 : Int) * 59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 = (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681 : Int) * 59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 := rfl
  have hBridge19 : (q11EdgeS001G016082P07LogP5 * (q11EdgeS001G016082P07LogY ^ 2)) = q11EdgeS001G016082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07LogY ^ 2) 5 q11EdgeS001G016082P07LogP5 q11EdgeS001G016082P07LogP6 q11EdgeS001G016082P07LogP5_exact hBridge19
def q11EdgeS001G016082P07LogPositive : QI := ⟨((543613021519 : Rat) / 1099511627776), ((543613021521 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P07LogPositive_exact : logPos q11EdgeS001G016082P07LogArgument q11EdgeS001G016082P07LogK = q11EdgeS001G016082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P07LogArgument q11EdgeS001G016082P07LogK q11EdgeS001G016082P07LogDown q11EdgeS001G016082P07LogUp q11EdgeS001G016082P07LogY q11EdgeS001G016082P07LogH0 q11EdgeS001G016082P07LogP6 q11EdgeS001G016082P07LogPositive
    q11EdgeS001G016082P07LogDown_exact q11EdgeS001G016082P07LogUp_exact q11EdgeS001G016082P07LogY_exact q11EdgeS001G016082P07LogH0_exact q11EdgeS001G016082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07LogDown = N3.frac (112668043381) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G016082P07LogUp = N3.frac (901344347049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P07LogY = N3.frac (-24770910091) (250106996853) := rfl
  have hBridge7 : q11EdgeS001G016082P07LogH0 = N3.frac (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164) (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695) := rfl
  have hBridge8 : q11EdgeS001G016082P07LogP6 = N3.frac (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681) (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (112668043381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112668043380 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (250106996853 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250106996852 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-24770910091 : Int) * 1 < (0 : Int) * 250106996853 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24770910090 rfl
  have hBridge16 : q11EdgeS001G016082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P07LogY) = N3.frac (24770910091) (250106996853) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24770910091) (250106996853))
  have hInt18 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-24770910091 : Int) * (52850268687835386434690270094954732945626148179493254601091325801138472409594077388579596701330994572495654518146164 : Int) * (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) = (-1309149253951562902781953723954629722511020908252870739664605301899989645499139016798601260085710246586898839557196556440540924 : Int) * 250106996853 * 52677008579379742027940909915914331322827749040739011383250477564136315176664632008934866813556400860836512983137695 := rfl
  have hBridge22 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0) = N3.frac (-1309149253951562902781953723954629722511020908252870739664605301899989645499139016798601260085710246586898839557196556440540924) (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1309149253951562902781953723954629722511020908252870739664605301899989645499139016798601260085710246586898839557196556440540924 : Int) * (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) = (-2618298507903125805563907447909259445022041816505741479329210603799979290998278033597202520171420493173797679114393112881081848 : Int) * 1 * 13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) = N3.frac (-2618298507903125805563907447909259445022041816505741479329210603799979290998278033597202520171420493173797679114393112881081848) (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14984282051216869144481375850011405300083576647540677068445774168167612102394275899469880973918887638965516253669498297287992411805712833386887970373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24770910091 : Int) * (53370780735096285122624166389073320731942518846136854270388959587279164242955771378223556248541600568029173281765804104385681 : Int) * (14984282051216869144481375850011405300083576647540677068445774168167612102394275899469880973918887638965516253669498297287992411805712833386887970373 : Int) = (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 250106996853 * 59911486842664612499237971688570500641785084652721988871010700001352561130439315080994956293946251388463215236531711014299027911272989841 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) = N3.frac (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971) (14984282051216869144481375850011405300083576647540677068445774168167612102394275899469880973918887638965516253669498297287992411805712833386887970373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (250106996853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-24770910091 : Int) * (-24770910091 : Int) * (62553509874826551903609 : Int) = (613597986736405628281 : Int) * 250106996853 * 250106996853 := rfl
  have hBridge37 : (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) = N3.frac (613597986736405628281) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P07LogY ^ 2) = (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogY) := pow_two q11EdgeS001G016082P07LogY
  have hBridge39 : (q11EdgeS001G016082P07LogY ^ 2) = N3.frac (613597986736405628281) (62553509874826551903609) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62553509874826551903609 - (613597986736405628281 : Int) * 1) * (62553509874826551903609 : Int) = (61939911888090146275328 : Int) * 1 * 62553509874826551903609 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2)) = N3.frac (61939911888090146275328) (62553509874826551903609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14984282051216869144481375850011405300083576647540677068445774168167612102394275899469880973918887638965516253669498297287992411805712833386887970373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62553509874826551903609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14837298687410177180192956267424132456900408951806231734046782722225328465519195663395540558017548844457727413729800994113547952070653792765572284416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61939911888090146275328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 62553509874826551903609 * (14837298687410177180192956267424132456900408951806231734046782722225328465519195663395540558017548844457727413729800994113547952070653792765572284416 : Int) = (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 14984282051216869144481375850011405300083576647540677068445774168167612102394275899469880973918887638965516253669498297287992411805712833386887970373 * (61939911888090146275328 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))) = N3.frac (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971) (14837298687410177180192956267424132456900408951806231734046782722225328465519195663395540558017548844457727413729800994113547952070653792765572284416) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14837298687410177180192956267424132456900408951806231734046782722225328465519195663395540558017548844457727413729800994113547952070653792765572284416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * (7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 : Int) = (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 1 * 14837298687410177180192956267424132456900408951806231734046782722225328465519195663395540558017548844457727413729800994113547952070653792765572284416 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2)))) = N3.frac (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971) (7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G016082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G016082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G016082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((901344347049 : Int) * 137438953472 - (112668043381 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (901344347048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112668043381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (901344347048 : Int) = (1 : Int) * 1099511627776 * (112668043381 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) / q11EdgeS001G016082P07LogDown) = N3.frac (1) (901344347048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2618298507903125805563907447909259445022041816505741479329210603799979290998278033597202520171420493173797679114393112881081848 : Int) * 7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 - (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835) * (408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440 : Int) = (-81088589438191469301905042092838367147006309890450492862725242084516933737935005363934721765259411905500440818174370682216052889874150112352289906477 : Int) * 13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 * 7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) = N3.frac (-81088589438191469301905042092838367147006309890450492862725242084516933737935005363934721765259411905500440818174370682216052889874150112352289906477) (408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-81088589438191469301905042092838367147006309890450492862725242084516933737935005363934721765259411905500440818174370682216052889874150112352289906477 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440) * (38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000 : Int) = (19238785147683374905890897140720835030629318670080736540938392324651352408935087890267630392107824147967691761304027505704867206349031926293614227752929800521460323 : Int) * 408025713903779872455306297354163642564761246174671372686286524861196532801777880743377365345482593222587503877569527338122568681942979301053237821440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogK : Rat) * L2.lo)) = N3.frac (19238785147683374905890897140720835030629318670080736540938392324651352408935087890267630392107824147967691761304027505704867206349031926293614227752929800521460323) (38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2618298507903125805563907447909259445022041816505741479329210603799979290998278033597202520171420493173797679114393112881081848 : Int) * 7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 + (1322042811075544967000624135607559352657754446117729079813374321535524644779879492899526867130905237543885180427680143188056482838806971 : Int) * 13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835) * (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) = (-27029529812682014864228910715489432830696492787219379957884097295245820854188699217669645007013487983372013747348181104123002691374487966413340379889 : Int) * 13174888418988383140074168994409542158776079156393185688824958369044188485553077256895075802020124887839244243621113125430673835 * 7418649343705088590096478133712066228450204475903115867023391361112664232759597831697770279008774422228863706864900497056773976035326896382786142208 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) = N3.frac (-27029529812682014864228910715489432830696492787219379957884097295245820854188699217669645007013487983372013747348181104123002691374487966413340379889) (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (901344347048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27029529812682014864228910715489432830696492787219379957884097295245820854188699217669645007013487983372013747348181104123002691374487966413340379889 : Int) * 901344347048 + (1 : Int) * 136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480) * (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) = (-27029529812531119624527566046181335916442182946146642626247254623643798377219082448804817712905419340510367328342567178438445524737578392982492646129 : Int) * 136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 * 901344347048 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) / q11EdgeS001G016082P07LogDown)) = N3.frac (-27029529812531119624527566046181335916442182946146642626247254623643798377219082448804817712905419340510367328342567178438445524737578392982492646129) (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27029529812531119624527566046181335916442182946146642626247254623643798377219082448804817712905419340510367328342567178438445524737578392982492646129 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480) * (12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000 : Int) = (6412928382580138387105461860354202346830582678710635904250411865294659138186112459139320793777894016981328956651797968493880341122481329351916722029829157651804639 : Int) * 136008571301259957485102099118054547521587082058223790895428841620398844267259293581125788448494197740862501292523175779374189560647659767017745940480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) / q11EdgeS001G016082P07LogDown)) + ((q11EdgeS001G016082P07LogK : Rat) * L2.hi)) = N3.frac (6412928382580138387105461860354202346830582678710635904250411865294659138186112459139320793777894016981328956651797968493880341122481329351916722029829157651804639) (12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543613021519 : Int) * 38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000 ≤ (19238785147683374905890897140720835030629318670080736540938392324651352408935087890267630392107824147967691761304027505704867206349031926293614227752929800521460323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6575366051112460680792793695475940086501551436358402674981262258187473193488424548204707225531243094681495241488186193812582692610121666271503724409813362328731648 rfl
  have hInt115 : (19238785147683374905890897140720835030629318670080736540938392324651352408935087890267630392107824147967691761304027505704867206349031926293614227752929800521460323 : Int) * 1099511627776 < ((543613021519 : Int)+1) * 38912364378335940595179204688469280487514614694087159412983562933082249908616817545259224447773227045305967700726464017688996189302728586297344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32336998327223479914386410992993340401013063257728756738002300674894776715128392997054517222241983950624472459238277823876413496692606920025840275590186637671268351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogK : Rat) * L2.lo))) = N3.frac (543613021519) 1099511627776 := root129_rdn_cert (543613021519 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543613021521 : Int)-1) * 12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000 < (6412928382580138387105461860354202346830582678710635904250411865294659138186112459139320793777894016981328956651797968493880341122481329351916722029829157651804639 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10126475254804710201888932446373832563911301724471972412583297738441806764030109365157533263099375368128725948638354921271534498035241854330615956922644450838052863 rfl
  have hInt119 : (6412928382580138387105461860354202346830582678710635904250411865294659138186112459139320793777894016981328956651797968493880341122481329351916722029829157651804639 : Int) * 1099511627776 ≤ (543613021521 : Int) * 12970788126111980198393068229489760162504871564695719804327854311027416636205605848419741482591075681768655900242154672562998729767576195432448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2844312871307269996504135783115927598593569840223747391744556572585609872175496483262208219491700313639929951603799751291464231732334341101832043077355549161947136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) / q11EdgeS001G016082P07LogDown)) + ((q11EdgeS001G016082P07LogK : Rat) * L2.hi))) = N3.frac (543613021521) 1099511627776 := root129_rup_cert (543613021521 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P07LogPositive.lo = N3.frac (543613021519) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G016082P07LogPositive.hi = N3.frac (543613021521) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543613021519 : Int) * 1099511627776 = (543613021519 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogK : Rat) * L2.lo))) = q11EdgeS001G016082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543613021521 : Int) * 1099511627776 = (543613021521 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P07LogY * q11EdgeS001G016082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P07LogY) * q11EdgeS001G016082P07LogP6) / ((1 : Rat) - (q11EdgeS001G016082P07LogY ^ 2))))) + ((q11EdgeS001G016082P07LogUp - q11EdgeS001G016082P07LogDown) / q11EdgeS001G016082P07LogDown)) + ((q11EdgeS001G016082P07LogK : Rat) * L2.hi))) = q11EdgeS001G016082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P07LogValue : QI := ⟨((543613021519 : Rat) / 1099511627776), ((543613021521 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G016082P07LogValue_exact : logI q11EdgeS001G016082P07LogArgument = q11EdgeS001G016082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P07LogArgument q11EdgeS001G016082P07LogK q11EdgeS001G016082P07LogPositive q11EdgeS001G016082P07LogValue q11EdgeS001G016082P07LogK_exact q11EdgeS001G016082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07LogArgument = N3.frac (156946865030699986973071263910366142249) (95726402239765709311587873168187890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (95726402239765709311587873168187890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95726402239765709311587873168187890624 rfl
  have hInt7 : (0 : Int) * 95726402239765709311587873168187890625 < (156946865030699986973071263910366142249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156946865030699986973071263910366142248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P07LogPositive.lo = N3.frac (543613021519) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G016082P07LogPositive.hi = N3.frac (543613021521) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G016082P07LogValue.lo = N3.frac (543613021519) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G016082P07LogValue.hi = N3.frac (543613021521) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543613021519 : Int) * 1099511627776 = (543613021519 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G016082P07LogPositive.lo = q11EdgeS001G016082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (543613021521 : Int) * 1099511627776 = (543613021521 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G016082P07LogPositive.hi = q11EdgeS001G016082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P07AtanMagnitude : Rat := ((12490256611961632307 : Rat) / 969718927343750000)
def q11EdgeS001G016082P07AtanReduced : Rat := ((969718927343750000 : Rat) / 12490256611961632307)
def q11EdgeS001G016082P07AtanRatio : Rat := ((969718927343750000 : Rat) / 12490256611961632307)
def q11EdgeS001G016082P07AtanDown : Rat := ((85363917605 : Rat) / 1099511627776)
def q11EdgeS001G016082P07AtanUp : Rat := ((42681958803 : Rat) / 549755813888)
def q11EdgeS001G016082P07AtanIndex : Nat := 0
theorem q11EdgeS001G016082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P07AtanArgument = q11EdgeS001G016082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P07AtanArgument = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (969718927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969718927343749999 rfl
  have hInt5 : (0 : Int) * 969718927343750000 ≤ (12490256611961632307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12490256611961632307 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P07AtanMagnitude = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hInt8 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12490256611961632307 : Int) * 969718927343750000 = (12490256611961632307 : Int) * 969718927343750000 := rfl
  have hBridge11 : q11EdgeS001G016082P07AtanArgument = q11EdgeS001G016082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P07AtanMagnitude = q11EdgeS001G016082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P07AtanMagnitude = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (969718927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969718927343749999 rfl
  have hInt5 : (1 : Int) * 969718927343750000 < (12490256611961632307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11520537684617882306 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (969718927343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 969718927343750000 * (12490256611961632307 : Int) = (969718927343750000 : Int) * 1 * (12490256611961632307 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P07AtanMagnitude) = N3.frac (969718927343750000) (12490256611961632307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P07AtanReduced = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hInt14 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (969718927343750000 : Int) * 12490256611961632307 = (969718927343750000 : Int) * 12490256611961632307 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P07AtanMagnitude) = q11EdgeS001G016082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P07AtanIndex_exact : atIdx q11EdgeS001G016082P07AtanReduced = q11EdgeS001G016082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P07AtanReduced = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12490256611961632307 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12490256611961632306 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (969718927343750000 : Int) * 8 < (1 : Int) * 12490256611961632307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4732505193211632306 rfl
  have hBridge13 : q11EdgeS001G016082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P07AtanIndex]
theorem q11EdgeS001G016082P07AtanRatio_exact : (q11EdgeS001G016082P07AtanReduced - (q11EdgeS001G016082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P07AtanReduced * ((q11EdgeS001G016082P07AtanIndex : Rat) / 4)) = q11EdgeS001G016082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P07AtanReduced = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((969718927343750000 : Int) * 1 - (0 : Int) * 12490256611961632307) * (12490256611961632307 : Int) = (969718927343750000 : Int) * 12490256611961632307 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P07AtanReduced - ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (969718927343750000) (12490256611961632307) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (969718927343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12490256611961632307 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P07AtanReduced * ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P07AtanReduced * ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (969718927343750000 : Int) * 1 * (12490256611961632307 : Int) = (969718927343750000 : Int) * 12490256611961632307 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P07AtanReduced - ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P07AtanReduced * ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (969718927343750000) (12490256611961632307) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P07AtanRatio = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hInt35 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12490256611961632307 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (969718927343750000 : Int) * 12490256611961632307 = (969718927343750000 : Int) * 12490256611961632307 := rfl
  have hBridge38 : ((q11EdgeS001G016082P07AtanReduced - ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P07AtanReduced * ((q11EdgeS001G016082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P07AtanDown_exact : rdn q11EdgeS001G016082P07AtanRatio = q11EdgeS001G016082P07AtanDown := by
  have hBridge1 : q11EdgeS001G016082P07AtanRatio = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hInt2 : 0 < (12490256611961632307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85363917605 : Int) * 12490256611961632307 ≤ (969718927343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124000723945935265 rfl
  have hInt4 : (969718927343750000 : Int) * 1099511627776 < ((85363917605 : Int)+1) * 12490256611961632307 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12366255888015697041 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P07AtanRatio) = N3.frac (85363917605) 1099511627776 := root129_rdn_cert (85363917605 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85363917605 : Int) * 1099511627776 = (85363917605 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P07AtanRatio) = q11EdgeS001G016082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P07AtanUp_exact : rup q11EdgeS001G016082P07AtanRatio = q11EdgeS001G016082P07AtanUp := by
  have hBridge1 : q11EdgeS001G016082P07AtanRatio = N3.frac (969718927343750000) (12490256611961632307) := rfl
  have hInt2 : 0 < (12490256611961632307 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85363917606 : Int)-1) * 12490256611961632307 < (969718927343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124000723945935264 rfl
  have hInt4 : (969718927343750000 : Int) * 1099511627776 ≤ (85363917606 : Int) * 12490256611961632307 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12366255888015697042 rfl
  have hBridge5 : (rup q11EdgeS001G016082P07AtanRatio) = N3.frac (85363917606) 1099511627776 := root129_rup_cert (85363917606 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P07AtanUp = N3.frac (42681958803) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85363917606 : Int) * 549755813888 = (42681958803 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P07AtanRatio) = q11EdgeS001G016082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P07AtanH0 : Rat := ((1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G016082P07AtanH1 : Rat := ((491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G016082P07AtanH2 : Rat := ((1219177878573890795164669251723894282603056858816247877011923415931037534893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082P07AtanH3 : Rat := ((144013680495355821739883515042517822666103836133199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082P07AtanH4 : Rat := ((13232601029901061861343711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P07AtanP1 : Rat := ((7286998428873228936025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082P07AtanP2 : Rat := ((53100346102400906952959103912111353542800625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082P07AtanP3 : Rat := ((386942138620820094721546059832371586461850797457919904067455015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082P07AtanP4 : Rat := ((2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082P07AtanP5 : Rat := ((20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082P07AtanP6 : Rat := ((149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082P07AtanH6_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 6 0 = q11EdgeS001G016082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P07AtanH5_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 5 1 = q11EdgeS001G016082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7286998428873228936025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH6)) = q11EdgeS001G016082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 5 0 q11EdgeS001G016082P07AtanH6 q11EdgeS001G016082P07AtanH5 q11EdgeS001G016082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8566a61d6dc9c441 : q11EdgeS001G016082P07AtanH4 = N3.frac (13232601029901061861343711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanH4_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 4 2 = q11EdgeS001G016082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH4 = N3.frac (13232601029901061861343711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8566a61d6dc9c441
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7286998428873228936025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7286998428873228936025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH5) = N3.frac (-7286998428873228936025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7286998428873228936025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13232601029901061861343711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH5)) = N3.frac (13232601029901061861343711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13232601029901061861343711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13232601029901061861343711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH5)) = q11EdgeS001G016082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 4 1 q11EdgeS001G016082P07AtanH5 q11EdgeS001G016082P07AtanH4 q11EdgeS001G016082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_598d46521f81a496 : q11EdgeS001G016082P07AtanH3 = N3.frac (144013680495355821739883515042517822666103836133199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanH3_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 3 3 = q11EdgeS001G016082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH3 = N3.frac (144013680495355821739883515042517822666103836133199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_598d46521f81a496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH4 = N3.frac (13232601029901061861343711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8566a61d6dc9c441
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7286998428873228936025 : Int) * (13232601029901061861343711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-96425942914795308897326199484885182833355088775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH4) = N3.frac (-96425942914795308897326199484885182833355088775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-96425942914795308897326199484885182833355088775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144013680495355821739883515042517822666103836133199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH4)) = N3.frac (144013680495355821739883515042517822666103836133199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144013680495355821739883515042517822666103836133199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144013680495355821739883515042517822666103836133199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH4)) = q11EdgeS001G016082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 3 2 q11EdgeS001G016082P07AtanH4 q11EdgeS001G016082P07AtanH3 q11EdgeS001G016082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9e6d96783f3e94f4 : q11EdgeS001G016082P07AtanH2 = N3.frac (1219177878573890795164669251723894282603056858816247877011923415931037534893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanH2_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 2 4 = q11EdgeS001G016082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH2 = N3.frac (1219177878573890795164669251723894282603056858816247877011923415931037534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e6d96783f3e94f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH3 = N3.frac (144013680495355821739883515042517822666103836133199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_598d46521f81a496
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7286998428873228936025 : Int) * (144013680495355821739883515042517822666103836133199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1049427463505909047311183258189649773077896343711212193269936312949593975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH3) = N3.frac (-1049427463505909047311183258189649773077896343711212193269936312949593975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1049427463505909047311183258189649773077896343711212193269936312949593975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219177878573890795164669251723894282603056858816247877011923415931037534893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH3)) = N3.frac (1219177878573890795164669251723894282603056858816247877011923415931037534893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219177878573890795164669251723894282603056858816247877011923415931037534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219177878573890795164669251723894282603056858816247877011923415931037534893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH3)) = q11EdgeS001G016082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 2 3 q11EdgeS001G016082P07AtanH3 q11EdgeS001G016082P07AtanH2 q11EdgeS001G016082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_74699f32e84cebc4 : q11EdgeS001G016082P07AtanH1 = N3.frac (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanH1_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 1 5 = q11EdgeS001G016082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH1 = N3.frac (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74699f32e84cebc4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH2 = N3.frac (1219177878573890795164669251723894282603056858816247877011923415931037534893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9e6d96783f3e94f4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7286998428873228936025 : Int) * (1219177878573890795164669251723894282603056858816247877011923415931037534893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1776829457136987701588182028371627854544110435931132845776182808754329522781305917914590640444065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH2) = N3.frac (-1776829457136987701588182028371627854544110435931132845776182808754329522781305917914590640444065) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1776829457136987701588182028371627854544110435931132845776182808754329522781305917914590640444065 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH2)) = N3.frac (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH2)) = q11EdgeS001G016082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 1 4 q11EdgeS001G016082P07AtanH2 q11EdgeS001G016082P07AtanH1 q11EdgeS001G016082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f8e463d32976e412 : q11EdgeS001G016082P07AtanH0 = N3.frac (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanH0_exact : hsum (-q11EdgeS001G016082P07AtanDown ^ 2) 0 6 = q11EdgeS001G016082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge8 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (-7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P07AtanH0 = N3.frac (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8e463d32976e412
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P07AtanH1 = N3.frac (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_74699f32e84cebc4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7286998428873228936025 : Int) * (491636175840593241331661832096794910618680634228455657011990428598178427132546661137389651441904991 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3582552040927645462911925443249797573303712703668984830230667960497445174810651147522868794634298584416814450390067200775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH1) = N3.frac (-3582552040927645462911925443249797573303712703668984830230667960497445174810651147522868794634298584416814450390067200775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3582552040927645462911925443249797573303712703668984830230667960497445174810651147522868794634298584416814450390067200775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH1)) = N3.frac (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P07AtanDown ^ 2)) * q11EdgeS001G016082P07AtanH1)) = q11EdgeS001G016082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P07AtanDown ^ 2) 0 5 q11EdgeS001G016082P07AtanH1 q11EdgeS001G016082P07AtanH0 q11EdgeS001G016082P07AtanH1_exact hBridge33
theorem q11EdgeS001G016082P07AtanP0_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58ceda59692a53aa : q11EdgeS001G016082P07AtanP1 = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP1_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP1 = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ceda59692a53aa
  have hBridge2 : q11EdgeS001G016082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP0 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7286998428873228936025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7286998428873228936025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP0 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 0 q11EdgeS001G016082P07AtanP0 q11EdgeS001G016082P07AtanP1 q11EdgeS001G016082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5f1da30eaf8ca009 : q11EdgeS001G016082P07AtanP2 = N3.frac (53100346102400906952959103912111353542800625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP2_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP2 = N3.frac (53100346102400906952959103912111353542800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f1da30eaf8ca009
  have hBridge2 : q11EdgeS001G016082P07AtanP1 = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58ceda59692a53aa
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7286998428873228936025 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (53100346102400906952959103912111353542800625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP1 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (53100346102400906952959103912111353542800625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53100346102400906952959103912111353542800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (53100346102400906952959103912111353542800625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP1 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 1 q11EdgeS001G016082P07AtanP1 q11EdgeS001G016082P07AtanP2 q11EdgeS001G016082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_865853bd5306ac85 : q11EdgeS001G016082P07AtanP3 = N3.frac (386942138620820094721546059832371586461850797457919904067455015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP3_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP3 = N3.frac (386942138620820094721546059832371586461850797457919904067455015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_865853bd5306ac85
  have hBridge2 : q11EdgeS001G016082P07AtanP2 = N3.frac (53100346102400906952959103912111353542800625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5f1da30eaf8ca009
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53100346102400906952959103912111353542800625 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (386942138620820094721546059832371586461850797457919904067455015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP2 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (386942138620820094721546059832371586461850797457919904067455015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (386942138620820094721546059832371586461850797457919904067455015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (386942138620820094721546059832371586461850797457919904067455015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP2 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 2 q11EdgeS001G016082P07AtanP2 q11EdgeS001G016082P07AtanP3 q11EdgeS001G016082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_df523eb2518b8617 : q11EdgeS001G016082P07AtanP4 = N3.frac (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP4_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP4 = N3.frac (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df523eb2518b8617
  have hBridge2 : q11EdgeS001G016082P07AtanP3 = N3.frac (386942138620820094721546059832371586461850797457919904067455015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_865853bd5306ac85
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (386942138620820094721546059832371586461850797457919904067455015625 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP3 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP3 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 3 q11EdgeS001G016082P07AtanP3 q11EdgeS001G016082P07AtanP4 q11EdgeS001G016082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e25d04973eca19a6 : q11EdgeS001G016082P07AtanP5 = N3.frac (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP5_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP5 = N3.frac (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e25d04973eca19a6
  have hBridge2 : q11EdgeS001G016082P07AtanP4 = N3.frac (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_df523eb2518b8617
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2819646756194763190317814027954721078529825673344932003205932677358584250623768500390625 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP4 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP4 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 4 q11EdgeS001G016082P07AtanP4 q11EdgeS001G016082P07AtanP5 q11EdgeS001G016082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_194a3f6c1b6915eb : q11EdgeS001G016082P07AtanP6 = N3.frac (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanP6_exact : (q11EdgeS001G016082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P07AtanP6 = N3.frac (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_194a3f6c1b6915eb
  have hBridge2 : q11EdgeS001G016082P07AtanP5 = N3.frac (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e25d04973eca19a6
  have hBridge3 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (85363917605 : Int) * (85363917605 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7286998428873228936025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P07AtanDown ^ 2) = (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanDown) := pow_two q11EdgeS001G016082P07AtanDown
  have hBridge10 : (q11EdgeS001G016082P07AtanDown ^ 2) = N3.frac (7286998428873228936025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20546761482368735766556471280460459879660024927058801153092246556171323107418575214354917071109515265634765625 : Int) * (7286998428873228936025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P07AtanP5 * (q11EdgeS001G016082P07AtanDown ^ 2)) = N3.frac (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P07AtanP5 * (q11EdgeS001G016082P07AtanDown ^ 2)) = q11EdgeS001G016082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P07AtanDown ^ 2) 5 q11EdgeS001G016082P07AtanP5 q11EdgeS001G016082P07AtanP6 q11EdgeS001G016082P07AtanP5_exact hBridge19
def q11EdgeS001G016082P07AtanSeries : QI := ⟨((2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Rat) / (9009 * 2 ^ 520)), ((2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G016082P07AtanShifted : QI := ⟨((2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Rat) / (9009 * 2 ^ 520)), ((2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G016082P07AtanPositive : QI := ⟨((4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082P07AtanValue : QI := ⟨((1641915805929 : Rat) / 1099511627776), ((1641915805931 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3532ed59e7e61921 : q11EdgeS001G016082P07AtanSeries.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc471394a7d094d7 : q11EdgeS001G016082P07AtanSeries.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanSeries_exact : atser q11EdgeS001G016082P07AtanRatio = q11EdgeS001G016082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P07AtanRatio q11EdgeS001G016082P07AtanDown q11EdgeS001G016082P07AtanUp q11EdgeS001G016082P07AtanH0 q11EdgeS001G016082P07AtanP6 q11EdgeS001G016082P07AtanSeries
    q11EdgeS001G016082P07AtanDown_exact q11EdgeS001G016082P07AtanUp_exact q11EdgeS001G016082P07AtanH0_exact q11EdgeS001G016082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07AtanDown = N3.frac (85363917605) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P07AtanUp = N3.frac (42681958803) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P07AtanH0 = N3.frac (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f8e463d32976e412
  have hBridge7 : q11EdgeS001G016082P07AtanP6 = N3.frac (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_194a3f6c1b6915eb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (85363917605 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85363917605 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (85363917605 : Int) * (1785916613473300007168640060754837431337182401726982909561416266122171356882860296730821361028501218600664083726723945708793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (152452838641935414679389699486178136593837083513878178797043904828359788572639536006855685526810936081269182241530884238065898976000765 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) = N3.frac (152452838641935414679389699486178136593837083513878178797043904828359788572639536006855685526810936081269182241530884238065898976000765) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (85363917605 : Int) * (149724218640453953915252684124096988453554627570716021771928323157335630781361687599711662949997982497254610813187179132968994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) = N3.frac (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat)) = N3.frac (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((152452838641935414679389699486178136593837083513878178797043904828359788572639536006855685526810936081269182241530884238065898976000765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) - ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat))) = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((152452838641935414679389699486178136593837083513878178797043904828359788572639536006855685526810936081269182241530884238065898976000765 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (12781045863496716441818097280324506917377873597313063793392275479968612237350860869965536617821159012811874736163252406949140554840040283203125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2395954247801130414587184555619013298249291738064366914990099489615708668131312462110306902189785980851964561218555300527687508649102731181208322925643800685945 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) + ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat))) = N3.frac (2395954247801130414587184555619013298249291738064366914990099489615708668131312462110306902189785980851964561218555300527687508649102731181208322925643800685945) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42681958803 : Int) * 1099511627776 - (85363917605 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082P07AtanUp - q11EdgeS001G016082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2395954247801130414587184555619013298249291738064366914990099489615708668131312462110306902189785980851964561218555300527687508649102731181208322925643800685945 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) + ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P07AtanUp - q11EdgeS001G016082P07AtanDown)) = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P07AtanSeries.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3532ed59e7e61921
  have hBridge52 : q11EdgeS001G016082P07AtanSeries.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc471394a7d094d7
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) - ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat))) = q11EdgeS001G016082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanH0) + ((q11EdgeS001G016082P07AtanDown * q11EdgeS001G016082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P07AtanUp - q11EdgeS001G016082P07AtanDown)) = q11EdgeS001G016082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_482d41f7c6383818 : q11EdgeS001G016082P07AtanShifted.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d35626e7e226b02c : q11EdgeS001G016082P07AtanShifted.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanShifted_exact : atanS q11EdgeS001G016082P07AtanReduced = q11EdgeS001G016082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P07AtanReduced q11EdgeS001G016082P07AtanRatio q11EdgeS001G016082P07AtanIndex q11EdgeS001G016082P07AtanSeries q11EdgeS001G016082P07AtanShifted
    q11EdgeS001G016082P07AtanIndex_exact q11EdgeS001G016082P07AtanRatio_exact q11EdgeS001G016082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07AtanSeries.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3532ed59e7e61921
  have hBridge5 : q11EdgeS001G016082P07AtanSeries.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc471394a7d094d7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P07AtanSeries.lo) = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P07AtanSeries.hi) = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P07AtanShifted.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_482d41f7c6383818
  have hBridge17 : q11EdgeS001G016082P07AtanShifted.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d35626e7e226b02c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P07AtanSeries.lo) = q11EdgeS001G016082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P07AtanSeries.hi) = q11EdgeS001G016082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_97a81409a29eb089 : q11EdgeS001G016082P07AtanPositive.lo = N3.frac (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3361b65516a4beca : q11EdgeS001G016082P07AtanPositive.hi = N3.frac (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P07AtanPositive_exact : atanP q11EdgeS001G016082P07AtanMagnitude = q11EdgeS001G016082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P07AtanMagnitude q11EdgeS001G016082P07AtanReduced q11EdgeS001G016082P07AtanShifted q11EdgeS001G016082P07AtanPositive
    q11EdgeS001G016082P07AtanReduced_exact q11EdgeS001G016082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07AtanMagnitude = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (969718927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969718927343749999 rfl
  have hInt7 : (1 : Int) * 969718927343750000 < (12490256611961632307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11520537684617882306 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P07AtanShifted.lo = N3.frac (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_482d41f7c6383818
  have hBridge24 : q11EdgeS001G016082P07AtanShifted.hi = N3.frac (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d35626e7e226b02c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2395954247829254247276981329631530107692498373312856035657368214713798813180577436105334170661449818534463560386734181350160260914767821994103031087968168881529 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P07AtanShifted.hi) = N3.frac (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2395954247801112700057617749170024938366461208297779429257293613709291026437497225613745933896620208618212261092163543269303186381266699672399314629811281154695 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P07AtanShifted.lo) = N3.frac (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P07AtanPositive.lo = N3.frac (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a81409a29eb089
  have hBridge46 : q11EdgeS001G016082P07AtanPositive.hi = N3.frac (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3361b65516a4beca
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P07AtanShifted.hi) = q11EdgeS001G016082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P07AtanShifted.lo) = q11EdgeS001G016082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P07AtanValue_exact : atanI q11EdgeS001G016082P07AtanArgument = q11EdgeS001G016082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P07AtanArgument q11EdgeS001G016082P07AtanMagnitude q11EdgeS001G016082P07AtanPositive q11EdgeS001G016082P07AtanValue
    q11EdgeS001G016082P07AtanMagnitude_exact q11EdgeS001G016082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07AtanArgument = N3.frac (12490256611961632307) (969718927343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (969718927343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969718927343749999 rfl
  have hInt7 : (0 : Int) * 969718927343750000 ≤ (12490256611961632307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12490256611961632307 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P07AtanPositive.lo = N3.frac (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97a81409a29eb089
  have hBridge10 : q11EdgeS001G016082P07AtanPositive.hi = N3.frac (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3361b65516a4beca
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641915805929 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1584162660561134669666003604012717446586967095831972279843491501651122253487340177995124174141102672128143038997590073939251805922357281448448191767006296000112748749737951232 rfl
  have hInt13 : (4403778592748177891770333268569340324120900679711352501780520464633210525222032356649981404282499727288296100483733695154041362642768884787854715206578075261961811674700686807 : Int) * 1099511627776 < ((1641915805929 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1364834938092499541028878993859266629645005723448224789002005691866684683693631128499213852035304383049090774732928794032952020499830869153295478738262542399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P07AtanPositive.lo) = N3.frac (1641915805929) 1099511627776 := root129_rdn_cert (1641915805929 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641915805931 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1586020179828924783587307934358664570937095266431078228801056786366405577413149472600357142200702874305260457719804978130051161126442057287115450126317381305878453218101428223 rfl
  have hInt17 : (4403778592750861678865782333373588831299371007638215913220037052610809228875956060201378216064659849048681771031349533042313956208406067972177529807797300748440874570684062249 : Int) * 1099511627776 ≤ (1641915805931 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1362977418824709427107574663513319505294877552849118840044440407151401359767821833893980883975704180871973356010713889842152665295746093314628220378951457094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082P07AtanPositive.hi) = N3.frac (1641915805931) 1099511627776 := root129_rup_cert (1641915805931 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P07AtanValue.lo = N3.frac (1641915805929) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P07AtanValue.hi = N3.frac (1641915805931) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641915805929 : Int) * 1099511627776 = (1641915805929 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P07AtanPositive.lo) = q11EdgeS001G016082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641915805931 : Int) * 1099511627776 = (1641915805931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P07AtanPositive.hi) = q11EdgeS001G016082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P07 : EV := ⟨⟨((-223478742561 : Rat) / 274877906944), ((-446957485121 : Rat) / 549755813888)⟩, ⟨((543613021519 : Rat) / 2199023255552), ((543613021521 : Rat) / 2199023255552)⟩, ⟨((1641915805929 : Rat) / 1099511627776), ((1641915805931 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P07AtU_exact : edge q11EdgeS001G016082P07U q11EdgeS001G016082Y = q11EdgeS001G016082P07 := by
  refine q11Edge082_exact q11EdgeS001G016082P07U q11EdgeS001G016082Y q11EdgeS001G016082P07LogArgument q11EdgeS001G016082P07AtanArgument q11EdgeS001G016082P07LogValue q11EdgeS001G016082P07AtanValue q11EdgeS001G016082P07
    q11EdgeS001G016082P07LogArgument_exact q11EdgeS001G016082P07AtanArgument_exact q11EdgeS001G016082P07LogValue_exact q11EdgeS001G016082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P07U = N3.frac (12490256611961632307) (9783987031868230625) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (9783987031868230625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9783987031868230624 rfl
  have hInt18 : (0 : Int) * 9783987031868230625 ≤ (12490256611961632307 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12490256611961632307 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P07LogValue.lo = N3.frac (543613021519) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G016082P07LogValue.hi = N3.frac (543613021521) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543613021519 : Int) * (2199023255552 : Int) = (543613021519 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) = N3.frac (543613021519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (543613021521 : Int) * (2199023255552 : Int) = (543613021521 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) = N3.frac (543613021521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P07AtanValue.lo = N3.frac (1641915805929) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P07AtanValue.hi = N3.frac (1641915805931) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543613021519 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655410234033 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655410234033) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12490256611961632307 : Int) * (-1655410234033 : Int) * (21515215015097426081669447680000 : Int) = (-20676498621139631404547563704131 : Int) * 9783987031868230625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) - (1 : Rat))) = N3.frac (-20676498621139631404547563704131) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1641915805929 : Int) * (1075760750754871304083472384 : Int) = (159219683411421867647109375 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.lo) = N3.frac (159219683411421867647109375) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20676498621139631404547563704131 : Int) * 1075760750754871304083472384 + (159219683411421867647109375 : Int) * 21515215015097426081669447680000) * (21515215015097426081669447680000 : Int) = (-17492104952911194051605376204131 : Int) * 21515215015097426081669447680000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.lo)) = N3.frac (-17492104952911194051605376204131) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((543613021521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655410234031 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1655410234031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9783987031868230625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12490256611961632307 : Int) * (-1655410234031 : Int) * (21515215015097426081669447680000 : Int) = (-20676498621114650891323640439517 : Int) * 9783987031868230625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) - (1 : Rat))) = N3.frac (-20676498621114650891323640439517) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1641915805931 : Int) * (1075760750754871304083472384 : Int) = (159219683411615811432578125 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.hi) = N3.frac (159219683411615811432578125) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-20676498621114650891323640439517 : Int) * 1075760750754871304083472384 + (159219683411615811432578125 : Int) * 21515215015097426081669447680000) * (21515215015097426081669447680000 : Int) = (-17492104952882334662672077939517 : Int) * 21515215015097426081669447680000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.hi)) = N3.frac (-17492104952882334662672077939517) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21515215015097426081669447680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-893914970244 : Int) * 21515215015097426081669447680000 ≤ (-17492104952911194051605376204131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10058844904098100514182968377344 rfl
  have hInt80 : (-17492104952911194051605376204131 : Int) * 1099511627776 < ((-893914970244 : Int)+1) * 21515215015097426081669447680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11456370110999325567486479302655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.lo))) = N3.frac (-893914970244) 1099511627776 := root129_rdn_cert (-893914970244 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (21515215015097426081669447680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-893914970242 : Int)-1) * 21515215015097426081669447680000 < (-17492104952882334662672077939517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20274863591672129646768641015807 rfl
  have hInt84 : (-17492104952882334662672077939517 : Int) * 1099511627776 ≤ (-893914970242 : Int) * 21515215015097426081669447680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1240351423425296434900806664192 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.hi))) = N3.frac (-893914970242) 1099511627776 := root129_rup_cert (-893914970242 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P07.g.lo = N3.frac (-223478742561) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-893914970244 : Int) * 274877906944 = (-223478742561 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.lo))) = q11EdgeS001G016082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P07.g.hi = N3.frac (-446957485121) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-893914970242 : Int) * 549755813888 = (-446957485121 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P07AtanValue.hi))) = q11EdgeS001G016082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P07.l.lo = N3.frac (543613021519) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543613021519 : Int) * 2199023255552 = (543613021519 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.lo) = q11EdgeS001G016082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P07.l.hi = N3.frac (543613021521) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (543613021521 : Int) * 2199023255552 = (543613021521 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P07LogValue.hi) = q11EdgeS001G016082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P07.a.lo = N3.frac (1641915805929) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1641915805929 : Int) * 1099511627776 = (1641915805929 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P07AtanValue.lo = q11EdgeS001G016082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P07.a.hi = N3.frac (1641915805931) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1641915805931 : Int) * 1099511627776 = (1641915805931 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P07AtanValue.hi = q11EdgeS001G016082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P07_exact : edge (q11EdgeS001G016082X - pinnedEdge 7) q11EdgeS001G016082Y = q11EdgeS001G016082P07 := by
  rw [q11EdgeS001G016082P07U_exact]
  exact q11EdgeS001G016082P07AtU_exact

end Li2Lean.P0.Q11Data
end
