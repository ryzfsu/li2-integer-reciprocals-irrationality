/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082P07U : Rat := ((199715026812282446963 : Rat) / 156645015046829950625)
def q11EdgeS001G025082P07LogArgument : Rat := ((40209763560737094200258996345198907923369 : Rat) / 24537660739021581638397813025539937890625)
def q11EdgeS001G025082P07AtanArgument : Rat := ((199715026812282446963 : Rat) / 17990876190625000000)
theorem q11EdgeS001G025082P07U_exact : q11EdgeS001G025082X - pinnedEdge 7 = q11EdgeS001G025082P07U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (36 : Int) * 1253160120374639605000) * (156645015046829950625 : Int) = (199715026812282446963 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 7) = N3.frac (199715026812282446963) (156645015046829950625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P07U = N3.frac (199715026812282446963) (156645015046829950625) := rfl
  have hInt9 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199715026812282446963 : Int) * 156645015046829950625 = (199715026812282446963 : Int) * 156645015046829950625 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 7) = q11EdgeS001G025082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P07LogArgument_exact : q11EdgeS001G025082P07U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P07LogArgument := by
  have hBridge1 : q11EdgeS001G025082P07U = N3.frac (199715026812282446963) (156645015046829950625) := rfl
  have hInt2 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199715026812282446963 : Int) * (199715026812282446963 : Int) * (24537660739021581638397813025539937890625 : Int) = (39886091934630696688921105720198907923369 : Int) * 156645015046829950625 * 156645015046829950625 := rfl
  have hBridge6 : (q11EdgeS001G025082P07U * q11EdgeS001G025082P07U) = N3.frac (39886091934630696688921105720198907923369) (24537660739021581638397813025539937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07U ^ 2) = (q11EdgeS001G025082P07U * q11EdgeS001G025082P07U) := pow_two q11EdgeS001G025082P07U
  have hBridge8 : (q11EdgeS001G025082P07U ^ 2) = N3.frac (39886091934630696688921105720198907923369) (24537660739021581638397813025539937890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39886091934630696688921105720198907923369 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 24537660739021581638397813025539937890625) * (24537660739021581638397813025539937890625 : Int) = (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P07U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P07LogArgument = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := rfl
  have hInt23 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 = (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 := rfl
  have hBridge26 : ((q11EdgeS001G025082P07U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P07AtanArgument_exact : q11EdgeS001G025082P07U / q11EdgeS001G025082Y = q11EdgeS001G025082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P07U = N3.frac (199715026812282446963) (156645015046829950625) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199715026812282446963 : Int) * 250632024074927921 * (17990876190625000000 : Int) = (199715026812282446963 : Int) * 156645015046829950625 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P07U / q11EdgeS001G025082Y) = N3.frac (199715026812282446963) (17990876190625000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P07AtanArgument = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hInt10 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199715026812282446963 : Int) * 17990876190625000000 = (199715026812282446963 : Int) * 17990876190625000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P07U / q11EdgeS001G025082Y) = q11EdgeS001G025082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P07LogK : Int := 1
def q11EdgeS001G025082P07LogDown : Rat := ((112610323411 : Rat) / 137438953472)
def q11EdgeS001G025082P07LogUp : Rat := ((900882587289 : Rat) / 1099511627776)
def q11EdgeS001G025082P07LogY : Rat := ((-24828630061 : Rat) / 250049276883)
theorem q11EdgeS001G025082P07LogK_exact : logRed q11EdgeS001G025082P07LogArgument = q11EdgeS001G025082P07LogK := by
  have hBridge1 : q11EdgeS001G025082P07LogArgument = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := rfl
  have hInt2 : (24537660739021581638397813025539937890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11885326610593690243658443559912456252646 : Int) * 40209763560737094200258996345198907923369 + (19476435750621808605020715571057067112727 : Int) * 24537660739021581638397813025539937890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P07LogArgument.num = (40209763560737094200258996345198907923369 : Int) ∧ q11EdgeS001G025082P07LogArgument.den = (24537660739021581638397813025539937890625 : Nat) := N3.canonical hInt2 (-11885326610593690243658443559912456252646) (19476435750621808605020715571057067112727) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40209763560737094200258996345198907923369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40209763560737094200258996345198907923369 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40209763560737094200258996345198907923369 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24537660739021581638397813025539937890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24537660739021581638397813025539937890625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24537660739021581638397813025539937890625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40209763560737094200258996345198907923369 : Int) * 1 * (24537660739021581638397813025539937890625 : Int) = (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P07LogArgument / pow2z (0 : Int)) = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24537660739021581638397813025539937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24537660739021581638397813025539937890624 rfl
  have hInt41 : (4 : Int) * 24537660739021581638397813025539937890625 < (40209763560737094200258996345198907923369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22478647726124956047185736933436972207606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40209763560737094200258996345198907923369 : Int) - (Nat.log2 24537660739021581638397813025539937890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G025082P07LogDown_exact : rdn (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK) = q11EdgeS001G025082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogArgument = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := rfl
  have hInt10 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49075321478043163276795626051079875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40209763560737094200258996345198907923369 : Int) * 1 * (49075321478043163276795626051079875781250 : Int) = (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK) = N3.frac (40209763560737094200258996345198907923369) (49075321478043163276795626051079875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49075321478043163276795626051079875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900882587288 : Int) * 49075321478043163276795626051079875781250 ≤ (40209763560737094200258996345198907923369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24251070371546301399113113158842741147344 rfl
  have hInt18 : (40209763560737094200258996345198907923369 : Int) * 1099511627776 < ((900882587288 : Int)+1) * 49075321478043163276795626051079875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24824251106496861877682512892237134633905 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK)) = N3.frac (900882587288) 1099511627776 := root129_rdn_cert (900882587288 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P07LogDown = N3.frac (112610323411) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900882587288 : Int) * 137438953472 = (112610323411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK)) = q11EdgeS001G025082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P07LogUp_exact : rup (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK) = q11EdgeS001G025082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogArgument = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := rfl
  have hInt10 : (24537660739021581638397813025539937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49075321478043163276795626051079875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40209763560737094200258996345198907923369 : Int) * 1 * (49075321478043163276795626051079875781250 : Int) = (40209763560737094200258996345198907923369 : Int) * 24537660739021581638397813025539937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK) = N3.frac (40209763560737094200258996345198907923369) (49075321478043163276795626051079875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49075321478043163276795626051079875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900882587289 : Int)-1) * 49075321478043163276795626051079875781250 < (40209763560737094200258996345198907923369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24251070371546301399113113158842741147343 rfl
  have hInt18 : (40209763560737094200258996345198907923369 : Int) * 1099511627776 ≤ (900882587289 : Int) * 49075321478043163276795626051079875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24824251106496861877682512892237134633906 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK)) = N3.frac (900882587289) 1099511627776 := root129_rup_cert (900882587289 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P07LogUp = N3.frac (900882587289) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900882587289 : Int) * 1099511627776 = (900882587289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P07LogArgument / pow2z q11EdgeS001G025082P07LogK)) = q11EdgeS001G025082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P07LogY_exact : logCoordinate q11EdgeS001G025082P07LogDown = q11EdgeS001G025082P07LogY := by
  have hBridge1 : q11EdgeS001G025082P07LogDown = N3.frac (112610323411) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((112610323411 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-24828630061 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P07LogDown - (1 : Rat)) = N3.frac (-24828630061) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((112610323411 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (250049276883 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P07LogDown + (1 : Rat)) = N3.frac (250049276883) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-24828630061 : Int) * 137438953472 * (250049276883 : Int) = (-24828630061 : Int) * 137438953472 * (250049276883 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P07LogDown - (1 : Rat)) / (q11EdgeS001G025082P07LogDown + (1 : Rat))) = N3.frac (-24828630061) (250049276883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P07LogDown = ((q11EdgeS001G025082P07LogDown - (1 : Rat)) / (q11EdgeS001G025082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P07LogDown = N3.frac (-24828630061) (250049276883) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt23 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-24828630061 : Int) * 250049276883 = (-24828630061 : Int) * 250049276883 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P07LogDown = q11EdgeS001G025082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P07LogH0 : Rat := ((52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124 : Rat) / 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695)
def q11EdgeS001G025082P07LogH1 : Rat := ((281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149 : Rat) / 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255)
def q11EdgeS001G025082P07LogH2 : Rat := ((2707806183049127311023239567022189486937102886569483911187904101575584 : Rat) / 13443622447844909904856353370895499997162662436546832051040239332727295)
def q11EdgeS001G025082P07LogH3 : Rat := ((6190723332785841729379982994361767365624253025 : Rat) / 43002637874749958885763545029911366180520031931)
def q11EdgeS001G025082P07LogH4 : Rat := ((77035466378130790658452 : Rat) / 687771049566823180152579)
def q11EdgeS001G025082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P07LogP1 : Rat := ((616460870705992863721 : Rat) / 62524640869711198195689)
def q11EdgeS001G025082P07LogP2 : Rat := ((380024005111590850464904118164978477965841 : Rat) / 3909330715886359898705776820901033289138184721)
def q11EdgeS001G025082P07LogP3 : Rat := ((234269929080269978413090663840344978647077504331105986406154361 : Rat) / 244429499051725634633751879470827272675684771573578764564367987867769)
def q11EdgeS001G025082P07LogP4 : Rat := ((144418244461054428842510467759577335515962916288995207912301386658401484341162837281 : Rat) / 15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841)
def q11EdgeS001G025082P07LogP5 : Rat := ((89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601 : Rat) / 955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449)
def q11EdgeS001G025082P07LogP6 : Rat := ((54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321 : Rat) / 59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361)
theorem q11EdgeS001G025082P07LogH6_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 6 0 = q11EdgeS001G025082P07LogH6 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P07LogH5_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 5 1 = q11EdgeS001G025082P07LogH5 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 62524640869711198195689 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH6)) = q11EdgeS001G025082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 5 0 q11EdgeS001G025082P07LogH6 q11EdgeS001G025082P07LogH5 q11EdgeS001G025082P07LogH6_exact hBridge32
theorem q11EdgeS001G025082P07LogH4_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 4 2 = q11EdgeS001G025082P07LogH4 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH4 = N3.frac (77035466378130790658452) (687771049566823180152579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (1 : Int) * (687771049566823180152579 : Int) = (616460870705992863721 : Int) * 62524640869711198195689 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH5) = N3.frac (616460870705992863721) (687771049566823180152579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 687771049566823180152579 + (616460870705992863721 : Int) * 9) * (687771049566823180152579 : Int) = (77035466378130790658452 : Int) * 9 * 687771049566823180152579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH5)) = N3.frac (77035466378130790658452) (687771049566823180152579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77035466378130790658452 : Int) * 687771049566823180152579 = (77035466378130790658452 : Int) * 687771049566823180152579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH5)) = q11EdgeS001G025082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 4 1 q11EdgeS001G025082P07LogH5 q11EdgeS001G025082P07LogH4 q11EdgeS001G025082P07LogH5_exact hBridge32
theorem q11EdgeS001G025082P07LogH3_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 3 3 = q11EdgeS001G025082P07LogH3 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH3 = N3.frac (6190723332785841729379982994361767365624253025) (43002637874749958885763545029911366180520031931) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH4 = N3.frac (77035466378130790658452) (687771049566823180152579) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (687771049566823180152579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (77035466378130790658452 : Int) * (43002637874749958885763545029911366180520031931 : Int) = (47489350678704745699476561517286482692819892 : Int) * 62524640869711198195689 * 687771049566823180152579 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH4) = N3.frac (47489350678704745699476561517286482692819892) (43002637874749958885763545029911366180520031931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43002637874749958885763545029911366180520031931 + (47489350678704745699476561517286482692819892 : Int) * 7) * (43002637874749958885763545029911366180520031931 : Int) = (6190723332785841729379982994361767365624253025 : Int) * 7 * 43002637874749958885763545029911366180520031931 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH4)) = N3.frac (6190723332785841729379982994361767365624253025) (43002637874749958885763545029911366180520031931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6190723332785841729379982994361767365624253025 : Int) * 43002637874749958885763545029911366180520031931 = (6190723332785841729379982994361767365624253025 : Int) * 43002637874749958885763545029911366180520031931 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH4)) = q11EdgeS001G025082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 3 2 q11EdgeS001G025082P07LogH4 q11EdgeS001G025082P07LogH3 q11EdgeS001G025082P07LogH4_exact hBridge32
theorem q11EdgeS001G025082P07LogH2_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 2 4 = q11EdgeS001G025082P07LogH2 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH2 = N3.frac (2707806183049127311023239567022189486937102886569483911187904101575584) (13443622447844909904856353370895499997162662436546832051040239332727295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH3 = N3.frac (6190723332785841729379982994361767365624253025) (43002637874749958885763545029911366180520031931) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43002637874749958885763545029911366180520031931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2688724489568981980971270674179099999432532487309366410208047866545459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (6190723332785841729379982994361767365624253025 : Int) * (2688724489568981980971270674179099999432532487309366410208047866545459 : Int) = (3816338696029066010393778568617897500914079852023500195971247006025 : Int) * 62524640869711198195689 * 43002637874749958885763545029911366180520031931 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH3) = N3.frac (3816338696029066010393778568617897500914079852023500195971247006025) (2688724489568981980971270674179099999432532487309366410208047866545459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2688724489568981980971270674179099999432532487309366410208047866545459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13443622447844909904856353370895499997162662436546832051040239332727295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2688724489568981980971270674179099999432532487309366410208047866545459 + (3816338696029066010393778568617897500914079852023500195971247006025 : Int) * 5) * (13443622447844909904856353370895499997162662436546832051040239332727295 : Int) = (2707806183049127311023239567022189486937102886569483911187904101575584 : Int) * 5 * 2688724489568981980971270674179099999432532487309366410208047866545459 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH3)) = N3.frac (2707806183049127311023239567022189486937102886569483911187904101575584) (13443622447844909904856353370895499997162662436546832051040239332727295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13443622447844909904856353370895499997162662436546832051040239332727295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13443622447844909904856353370895499997162662436546832051040239332727295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2707806183049127311023239567022189486937102886569483911187904101575584 : Int) * 13443622447844909904856353370895499997162662436546832051040239332727295 = (2707806183049127311023239567022189486937102886569483911187904101575584 : Int) * 13443622447844909904856353370895499997162662436546832051040239332727295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH3)) = q11EdgeS001G025082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 2 3 q11EdgeS001G025082P07LogH3 q11EdgeS001G025082P07LogH2 q11EdgeS001G025082P07LogH3_exact hBridge32
theorem q11EdgeS001G025082P07LogH1_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 1 5 = q11EdgeS001G025082P07LogH1 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH1 = N3.frac (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149) (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH2 = N3.frac (2707806183049127311023239567022189486937102886569483911187904101575584) (13443622447844909904856353370895499997162662436546832051040239332727295) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13443622447844909904856353370895499997162662436546832051040239332727295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (2707806183049127311023239567022189486937102886569483911187904101575584 : Int) * (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) = (1669256557305536116466430571644131393126731748968360355238303472042436931005348216292988064 : Int) * 62524640869711198195689 * 13443622447844909904856353370895499997162662436546832051040239332727295 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH2) = N3.frac (1669256557305536116466430571644131393126731748968360355238303472042436931005348216292988064) (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 + (1669256557305536116466430571644131393126731748968360355238303472042436931005348216292988064 : Int) * 3) * (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) = (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149 : Int) * 3 * 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH2)) = N3.frac (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149) (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149 : Int) * 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 = (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149 : Int) * 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH2)) = q11EdgeS001G025082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 1 4 q11EdgeS001G025082P07LogH2 q11EdgeS001G025082P07LogH1 q11EdgeS001G025082P07LogH2_exact hBridge32
theorem q11EdgeS001G025082P07LogH0_exact : hsum (q11EdgeS001G025082P07LogY ^ 2) 0 6 = q11EdgeS001G025082P07LogH0 := by
  have hBridge1 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt2 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge6 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge8 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P07LogH0 = N3.frac (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124) (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P07LogH1 = N3.frac (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149) (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255) := rfl
  have hInt19 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (616460870705992863721 : Int) * (281855145070469121062878394231322563868758418557341281900325345323052787450268593726786865149 : Int) * (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) = (173752668143105326701355730740127445823714803906671432249214336717643387833737930312558227550126974424350761359429 : Int) * 62524640869711198195689 * 840557665539490754839235890979035297426895060425118764635261125553031051557789736531481631255 := rfl
  have hBridge23 : ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH1) = N3.frac (173752668143105326701355730740127445823714803906671432249214336717643387833737930312558227550126974424350761359429) (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 + (173752668143105326701355730740127445823714803906671432249214336717643387833737930312558227550126974424350761359429 : Int) * 1) * (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) = (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124 : Int) * 1 * 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH1)) = N3.frac (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124) (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124 : Int) * 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 = (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124 : Int) * 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P07LogY ^ 2) * q11EdgeS001G025082P07LogH1)) = q11EdgeS001G025082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 0 5 q11EdgeS001G025082P07LogH1 q11EdgeS001G025082P07LogH0 q11EdgeS001G025082P07LogH1_exact hBridge32
theorem q11EdgeS001G025082P07LogP0_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P07LogP0 := by
  have hBridge1 : q11EdgeS001G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P07LogP1_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P07LogP1 := by
  have hBridge1 : q11EdgeS001G025082P07LogP1 = N3.frac (616460870705992863721) (62524640869711198195689) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (616460870705992863721 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 1 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP0 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (616460870705992863721 : Int) * 62524640869711198195689 = (616460870705992863721 : Int) * 62524640869711198195689 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP0 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 0 q11EdgeS001G025082P07LogP0 q11EdgeS001G025082P07LogP1 q11EdgeS001G025082P07LogP0_exact hBridge19
theorem q11EdgeS001G025082P07LogP2_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P07LogP2 := by
  have hBridge1 : q11EdgeS001G025082P07LogP2 = N3.frac (380024005111590850464904118164978477965841) (3909330715886359898705776820901033289138184721) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP1 = N3.frac (616460870705992863721) (62524640869711198195689) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3909330715886359898705776820901033289138184721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (616460870705992863721 : Int) * (616460870705992863721 : Int) * (3909330715886359898705776820901033289138184721 : Int) = (380024005111590850464904118164978477965841 : Int) * 62524640869711198195689 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP1 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (380024005111590850464904118164978477965841) (3909330715886359898705776820901033289138184721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3909330715886359898705776820901033289138184721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3909330715886359898705776820901033289138184721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (380024005111590850464904118164978477965841 : Int) * 3909330715886359898705776820901033289138184721 = (380024005111590850464904118164978477965841 : Int) * 3909330715886359898705776820901033289138184721 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP1 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 1 q11EdgeS001G025082P07LogP1 q11EdgeS001G025082P07LogP2 q11EdgeS001G025082P07LogP1_exact hBridge19
theorem q11EdgeS001G025082P07LogP3_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P07LogP3 := by
  have hBridge1 : q11EdgeS001G025082P07LogP3 = N3.frac (234269929080269978413090663840344978647077504331105986406154361) (244429499051725634633751879470827272675684771573578764564367987867769) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP2 = N3.frac (380024005111590850464904118164978477965841) (3909330715886359898705776820901033289138184721) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (3909330715886359898705776820901033289138184721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244429499051725634633751879470827272675684771573578764564367987867769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380024005111590850464904118164978477965841 : Int) * (616460870705992863721 : Int) * (244429499051725634633751879470827272675684771573578764564367987867769 : Int) = (234269929080269978413090663840344978647077504331105986406154361 : Int) * 3909330715886359898705776820901033289138184721 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP2 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (234269929080269978413090663840344978647077504331105986406154361) (244429499051725634633751879470827272675684771573578764564367987867769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244429499051725634633751879470827272675684771573578764564367987867769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244429499051725634633751879470827272675684771573578764564367987867769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (234269929080269978413090663840344978647077504331105986406154361 : Int) * 244429499051725634633751879470827272675684771573578764564367987867769 = (234269929080269978413090663840344978647077504331105986406154361 : Int) * 244429499051725634633751879470827272675684771573578764564367987867769 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP2 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 2 q11EdgeS001G025082P07LogP2 q11EdgeS001G025082P07LogP3 q11EdgeS001G025082P07LogP2_exact hBridge19
theorem q11EdgeS001G025082P07LogP4_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P07LogP4 := by
  have hBridge1 : q11EdgeS001G025082P07LogP4 = N3.frac (144418244461054428842510467759577335515962916288995207912301386658401484341162837281) (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP3 = N3.frac (234269929080269978413090663840344978647077504331105986406154361) (244429499051725634633751879470827272675684771573578764564367987867769) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (244429499051725634633751879470827272675684771573578764564367987867769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (234269929080269978413090663840344978647077504331105986406154361 : Int) * (616460870705992863721 : Int) * (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 : Int) = (144418244461054428842510467759577335515962916288995207912301386658401484341162837281 : Int) * 244429499051725634633751879470827272675684771573578764564367987867769 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP3 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (144418244461054428842510467759577335515962916288995207912301386658401484341162837281) (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144418244461054428842510467759577335515962916288995207912301386658401484341162837281 : Int) * 15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 = (144418244461054428842510467759577335515962916288995207912301386658401484341162837281 : Int) * 15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP3 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 3 q11EdgeS001G025082P07LogP3 q11EdgeS001G025082P07LogP4 q11EdgeS001G025082P07LogP3_exact hBridge19
theorem q11EdgeS001G025082P07LogP5_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P07LogP5 := by
  have hBridge1 : q11EdgeS001G025082P07LogP5 = N3.frac (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601) (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP4 = N3.frac (144418244461054428842510467759577335515962916288995207912301386658401484341162837281) (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (144418244461054428842510467759577335515962916288995207912301386658401484341162837281 : Int) * (616460870705992863721 : Int) * (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 : Int) = (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601 : Int) * 15282866646172559178895198017800641771398092007729432084277475010055110028323449755117847841 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP4 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601) (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601 : Int) * 955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 = (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601 : Int) * 955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP4 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 4 q11EdgeS001G025082P07LogP4 q11EdgeS001G025082P07LogP5 q11EdgeS001G025082P07LogP4_exact hBridge19
theorem q11EdgeS001G025082P07LogP6_exact : (q11EdgeS001G025082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P07LogP6 := by
  have hBridge1 : q11EdgeS001G025082P07LogP6 = N3.frac (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321) (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361) := rfl
  have hBridge2 : q11EdgeS001G025082P07LogP5 = N3.frac (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601) (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449) := rfl
  have hBridge3 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hInt4 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge8 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge10 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge9.trans hBridge8
  have hInt11 : (955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89028196726292544302226358412949979520955644288732657675154521393296025636848786196088384921194731182601 : Int) * (616460870705992863721 : Int) * (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 : Int) = (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321 : Int) * 955555748511626903246785303117399636193071884547026481033609649889856725231580095494507438182239876107080044157449 * 62524640869711198195689 := rfl
  have hBridge15 : (q11EdgeS001G025082P07LogP5 * (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321) (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321 : Int) * 59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 = (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321 : Int) * 59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 := rfl
  have hBridge19 : (q11EdgeS001G025082P07LogP5 * (q11EdgeS001G025082P07LogY ^ 2)) = q11EdgeS001G025082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07LogY ^ 2) 5 q11EdgeS001G025082P07LogP5 q11EdgeS001G025082P07LogP6 q11EdgeS001G025082P07LogP5_exact hBridge19
def q11EdgeS001G025082P07LogPositive : QI := ⟨((8485149939 : Rat) / 17179869184), ((271524798049 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P07LogPositive_exact : logPos q11EdgeS001G025082P07LogArgument q11EdgeS001G025082P07LogK = q11EdgeS001G025082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P07LogArgument q11EdgeS001G025082P07LogK q11EdgeS001G025082P07LogDown q11EdgeS001G025082P07LogUp q11EdgeS001G025082P07LogY q11EdgeS001G025082P07LogH0 q11EdgeS001G025082P07LogP6 q11EdgeS001G025082P07LogPositive
    q11EdgeS001G025082P07LogDown_exact q11EdgeS001G025082P07LogUp_exact q11EdgeS001G025082P07LogY_exact q11EdgeS001G025082P07LogH0_exact q11EdgeS001G025082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07LogDown = N3.frac (112610323411) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G025082P07LogUp = N3.frac (900882587289) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P07LogY = N3.frac (-24828630061) (250049276883) := rfl
  have hBridge7 : q11EdgeS001G025082P07LogH0 = N3.frac (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124) (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695) := rfl
  have hBridge8 : q11EdgeS001G025082P07LogP6 = N3.frac (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321) (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (112610323411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112610323410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (250049276883 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250049276882 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-24828630061 : Int) * 1 < (0 : Int) * 250049276883 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24828630060 rfl
  have hBridge16 : q11EdgeS001G025082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P07LogY) = N3.frac (24828630061) (250049276883) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-24828630061) (250049276883))
  have hInt18 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-24828630061 : Int) * (52729318836282585005274547402197107436442668453993127889097745080659763275570643182510467327573320160313753190019124 : Int) * (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) = (-1309196750754579327552747471188360559143707084879870170594669747676983868176977098250384098536545271113943391645443467311286564 : Int) * 250049276883 * 52555566168139479678573191671456979990618953650086456456848530743942119887736905252197909100023193185889402428659695 := rfl
  have hBridge22 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0) = N3.frac (-1309196750754579327552747471188360559143707084879870170594669747676983868176977098250384098536545271113943391645443467311286564) (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1309196750754579327552747471188360559143707084879870170594669747676983868176977098250384098536545271113943391645443467311286564 : Int) * (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) = (-2618393501509158655105494942376721118287414169759740341189339495353967736353954196500768197073090542227886783290886934622573128 : Int) * 1 * 13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) = N3.frac (-2618393501509158655105494942376721118287414169759740341189339495353967736353954196500768197073090542227886783290886934622573128) (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14939389087480518518662623644878934855250828997304380335916446453716078811895424565444410357936478244045269771935512753596726301013361156645640625763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (24828630061 : Int) * (54882399671274725293775834411319012133898396443170444389858920808402390841268326867331343714233878543182364499171256959318321 : Int) * (14939389087480518518662623644878934855250828997304380335916446453716078811895424565444410357936478244045269771935512753596726301013361156645640625763 : Int) = (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 250049276883 * 59745780006677542920645582056989782681589731495405919213591403432477323313737361428770224538991946435851232255033102644946257175029037361 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) = N3.frac (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581) (14939389087480518518662623644878934855250828997304380335916446453716078811895424565444410357936478244045269771935512753596726301013361156645640625763) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (250049276883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-24828630061 : Int) * (-24828630061 : Int) * (62524640869711198195689 : Int) = (616460870705992863721 : Int) * 250049276883 * 250049276883 := rfl
  have hBridge37 : (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) = N3.frac (616460870705992863721) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P07LogY ^ 2) = (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogY) := pow_two q11EdgeS001G025082P07LogY
  have hBridge39 : (q11EdgeS001G025082P07LogY ^ 2) = N3.frac (616460870705992863721) (62524640869711198195689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 62524640869711198195689 - (616460870705992863721 : Int) * 1) * (62524640869711198195689 : Int) = (61908179999005205331968 : Int) * 1 * 62524640869711198195689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2)) = N3.frac (61908179999005205331968) (62524640869711198195689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14939389087480518518662623644878934855250828997304380335916446453716078811895424565444410357936478244045269771935512753596726301013361156645640625763 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (62524640869711198195689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14792094378121456387739153984841802550453765620783624651996761374746436830490343265625507522786181629042451487151422142780447168085397726499287597056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (61908179999005205331968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 62524640869711198195689 * (14792094378121456387739153984841802550453765620783624651996761374746436830490343265625507522786181629042451487151422142780447168085397726499287597056 : Int) = (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 14939389087480518518662623644878934855250828997304380335916446453716078811895424565444410357936478244045269771935512753596726301013361156645640625763 * (61908179999005205331968 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))) = N3.frac (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581) (14792094378121456387739153984841802550453765620783624651996761374746436830490343265625507522786181629042451487151422142780447168085397726499287597056) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14792094378121456387739153984841802550453765620783624651996761374746436830490343265625507522786181629042451487151422142780447168085397726499287597056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * (7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 : Int) = (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 1 * 14792094378121456387739153984841802550453765620783624651996761374746436830490343265625507522786181629042451487151422142780447168085397726499287597056 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2)))) = N3.frac (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581) (7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G025082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G025082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G025082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900882587289 : Int) * 137438953472 - (112610323411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900882587288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (112610323411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (900882587288 : Int) = (1 : Int) * 1099511627776 * (112610323411 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) / q11EdgeS001G025082P07LogDown) = N3.frac (1) (900882587288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2618393501509158655105494942376721118287414169759740341189339495353967736353954196500768197073090542227886783290886934622573128 : Int) * 7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 - (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685) * (406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040 : Int) = (-81049988099902196901265366702161214974414224291525664247688277731340178368787860175296746882149320557717145156669679028792380586791166386495473694907 : Int) * 13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 * 7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) = N3.frac (-81049988099902196901265366702161214974414224291525664247688277731340178368787860175296746882149320557717145156669679028792380586791166386495473694907) (406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-81049988099902196901265366702161214974414224291525664247688277731340178368787860175296746882149320557717145156669679028792380586791166386495473694907 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040) * (38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000 : Int) = (19160291767245692457437892459806190197049395435833079882345774720513051519660939304905769327693453320568419200006387357171172810633973187508659721115741966791037493 : Int) * 406782595398340050662826734583149570137478554571549677929910937805527012838484439804701456876619994798667415896664108926462297122348437478730408919040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogK : Rat) * L2.lo)) = N3.frac (19160291767245692457437892459806190197049395435833079882345774720513051519660939304905769327693453320568419200006387357171172810633973187508659721115741966791037493) (38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2618393501509158655105494942376721118287414169759740341189339495353967736353954196500768197073090542227886783290886934622573128 : Int) * 7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 + (1362654798298028162618559738460233463328533483048597173724780004732518022625785859825396959390750670381880541809182680127286318848647581 : Int) * 13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685) * (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) = (-27016662699917434957817527868091057801061199536853175188184310680743484189422427730935970145856175630728054194309224056397790163992388297140707486999 : Int) * 13141481316519936087111099846637175957697269483798211847466841405583721110734706297664371916865364774660258076499340729637330685 * 7396047189060728193869576992420901275226882810391812325998380687373218415245171632812753761393090814521225743575711071390223584042698863249643798528 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) = N3.frac (-27016662699917434957817527868091057801061199536853175188184310680743484189422427730935970145856175630728054194309224056397790163992388297140707486999) (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900882587288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-27016662699917434957817527868091057801061199536853175188184310680743484189422427730935970145856175630728054194309224056397790163992388297140707486999 : Int) * 900882587288 + (1 : Int) * 135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680) * (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) = (-27016662699766922337882999468021318118501473440010222516447211689415084658005359053707729190974485714548540667529820808532498071727446661853208079639 : Int) * 135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 * 900882587288 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) / q11EdgeS001G025082P07LogDown)) = N3.frac (-27016662699766922337882999468021318118501473440010222516447211689415084658005359053707729190974485714548540667529820808532498071727446661853208079639) (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-27016662699766922337882999468021318118501473440010222516447211689415084658005359053707729190974485714548540667529820808532498071727446661853208079639 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680) * (12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000 : Int) = (6386763922434349760390189683686350427951345424376145107764884692860711707290064013092924947980856989051810325673923902267607078499437370316604471537238786162615449 : Int) * 135594198466113350220942244861049856712492851523849892643303645935175670946161479934900485625539998266222471965554702975487432374116145826243469639680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) / q11EdgeS001G025082P07LogDown)) + ((q11EdgeS001G025082P07LogK : Rat) * L2.hi)) = N3.frac (6386763922434349760390189683686350427951345424376145107764884692860711707290064013092924947980856989051810325673923902267607078499437370316604471537238786162615449) (12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543049596096 : Int) * 38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000 ≤ (19160291767245692457437892459806190197049395435833079882345774720513051519660939304905769327693453320568419200006387357171172810633973187508659721115741966791037493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3787545824691532584389875857790174615368843561208905155805676805427593832707010452163836153473946939463912421302059953326691212348494493421664804409369176276205568 rfl
  have hInt115 : (19160291767245692457437892459806190197049395435833079882345774720513051519660939304905769327693453320568419200006387357171172810633973187508659721115741966791037493 : Int) * 1099511627776 < ((543049596096 : Int)+1) * 38793811359247212473185227831187207235095839936404197495452016621163083347176021557302613914167403678766957845369730847021321975931972263215104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35006265534555679888795351973397032619726996375195292339646339815735489514469011105138777760693456739303045424067670893694630763583477769793439195590630823723794431 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogK : Rat) * L2.lo))) = N3.frac (543049596096) 1099511627776 := root129_rdn_cert (543049596096 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543049596098 : Int)-1) * 12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000 < (6386763922434349760390189683686350427951345424376145107764884692860711707290064013092924947980856989051810325673923902267607078499437370316604471537238786162615449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9352743030606889080336314932127349635310944595668432217979243969996551408191076939785261253972717675521514611233731578347030307784954371119982774059696967515111423 rfl
  have hInt119 : (6386763922434349760390189683686350427951345424376145107764884692860711707290064013092924947980856989051810325673923902267607078499437370316604471537238786162615449 : Int) * 1099511627776 ≤ (543049596098 : Int) * 12931270453082404157728409277062402411698613312134732498484005540387694449058673852434204638055801226255652615123243615673773991977324087738368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3578527422475515077392094344935052776387668716466300280504761570391143040867596912648943384083083550734138003889512037326743684192369716618385225940303032484888576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) / q11EdgeS001G025082P07LogDown)) + ((q11EdgeS001G025082P07LogK : Rat) * L2.hi))) = N3.frac (543049596098) 1099511627776 := root129_rup_cert (543049596098 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P07LogPositive.lo = N3.frac (8485149939) (17179869184) := rfl
  have hBridge122 : q11EdgeS001G025082P07LogPositive.hi = N3.frac (271524798049) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543049596096 : Int) * 17179869184 = (8485149939 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogK : Rat) * L2.lo))) = q11EdgeS001G025082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543049596098 : Int) * 549755813888 = (271524798049 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P07LogY * q11EdgeS001G025082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P07LogY) * q11EdgeS001G025082P07LogP6) / ((1 : Rat) - (q11EdgeS001G025082P07LogY ^ 2))))) + ((q11EdgeS001G025082P07LogUp - q11EdgeS001G025082P07LogDown) / q11EdgeS001G025082P07LogDown)) + ((q11EdgeS001G025082P07LogK : Rat) * L2.hi))) = q11EdgeS001G025082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P07LogValue : QI := ⟨((8485149939 : Rat) / 17179869184), ((271524798049 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P07LogValue_exact : logI q11EdgeS001G025082P07LogArgument = q11EdgeS001G025082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P07LogArgument q11EdgeS001G025082P07LogK q11EdgeS001G025082P07LogPositive q11EdgeS001G025082P07LogValue q11EdgeS001G025082P07LogK_exact q11EdgeS001G025082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07LogArgument = N3.frac (40209763560737094200258996345198907923369) (24537660739021581638397813025539937890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24537660739021581638397813025539937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24537660739021581638397813025539937890624 rfl
  have hInt7 : (0 : Int) * 24537660739021581638397813025539937890625 < (40209763560737094200258996345198907923369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40209763560737094200258996345198907923368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P07LogPositive.lo = N3.frac (8485149939) (17179869184) := rfl
  have hBridge10 : q11EdgeS001G025082P07LogPositive.hi = N3.frac (271524798049) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082P07LogValue.lo = N3.frac (8485149939) (17179869184) := rfl
  have hBridge12 : q11EdgeS001G025082P07LogValue.hi = N3.frac (271524798049) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8485149939 : Int) * 17179869184 = (8485149939 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS001G025082P07LogPositive.lo = q11EdgeS001G025082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (271524798049 : Int) * 549755813888 = (271524798049 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082P07LogPositive.hi = q11EdgeS001G025082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P07AtanMagnitude : Rat := ((199715026812282446963 : Rat) / 17990876190625000000)
def q11EdgeS001G025082P07AtanReduced : Rat := ((17990876190625000000 : Rat) / 199715026812282446963)
def q11EdgeS001G025082P07AtanRatio : Rat := ((17990876190625000000 : Rat) / 199715026812282446963)
def q11EdgeS001G025082P07AtanDown : Rat := ((99047016547 : Rat) / 1099511627776)
def q11EdgeS001G025082P07AtanUp : Rat := ((24761754137 : Rat) / 274877906944)
def q11EdgeS001G025082P07AtanIndex : Nat := 0
theorem q11EdgeS001G025082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P07AtanArgument = q11EdgeS001G025082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P07AtanArgument = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17990876190625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17990876190624999999 rfl
  have hInt5 : (0 : Int) * 17990876190625000000 ≤ (199715026812282446963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199715026812282446963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P07AtanMagnitude = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hInt8 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199715026812282446963 : Int) * 17990876190625000000 = (199715026812282446963 : Int) * 17990876190625000000 := rfl
  have hBridge11 : q11EdgeS001G025082P07AtanArgument = q11EdgeS001G025082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P07AtanMagnitude = q11EdgeS001G025082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P07AtanMagnitude = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17990876190625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17990876190624999999 rfl
  have hInt5 : (1 : Int) * 17990876190625000000 < (199715026812282446963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181724150621657446962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17990876190625000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17990876190625000000 * (199715026812282446963 : Int) = (17990876190625000000 : Int) * 1 * (199715026812282446963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P07AtanMagnitude) = N3.frac (17990876190625000000) (199715026812282446963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P07AtanReduced = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hInt14 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17990876190625000000 : Int) * 199715026812282446963 = (17990876190625000000 : Int) * 199715026812282446963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P07AtanMagnitude) = q11EdgeS001G025082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P07AtanIndex_exact : atIdx q11EdgeS001G025082P07AtanReduced = q11EdgeS001G025082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P07AtanReduced = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199715026812282446963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199715026812282446962 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17990876190625000000 : Int) * 8 < (1 : Int) * 199715026812282446963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55788017287282446962 rfl
  have hBridge13 : q11EdgeS001G025082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P07AtanIndex]
theorem q11EdgeS001G025082P07AtanRatio_exact : (q11EdgeS001G025082P07AtanReduced - (q11EdgeS001G025082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P07AtanReduced * ((q11EdgeS001G025082P07AtanIndex : Rat) / 4)) = q11EdgeS001G025082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P07AtanReduced = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17990876190625000000 : Int) * 1 - (0 : Int) * 199715026812282446963) * (199715026812282446963 : Int) = (17990876190625000000 : Int) * 199715026812282446963 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P07AtanReduced - ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (17990876190625000000) (199715026812282446963) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17990876190625000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199715026812282446963 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P07AtanReduced * ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P07AtanReduced * ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17990876190625000000 : Int) * 1 * (199715026812282446963 : Int) = (17990876190625000000 : Int) * 199715026812282446963 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P07AtanReduced - ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P07AtanReduced * ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17990876190625000000) (199715026812282446963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P07AtanRatio = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hInt35 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199715026812282446963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17990876190625000000 : Int) * 199715026812282446963 = (17990876190625000000 : Int) * 199715026812282446963 := rfl
  have hBridge38 : ((q11EdgeS001G025082P07AtanReduced - ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P07AtanReduced * ((q11EdgeS001G025082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P07AtanDown_exact : rdn q11EdgeS001G025082P07AtanRatio = q11EdgeS001G025082P07AtanDown := by
  have hBridge1 : q11EdgeS001G025082P07AtanRatio = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hInt2 : 0 < (199715026812282446963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99047016547 : Int) * 199715026812282446963 ≤ (17990876190625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 109887633618089103239 rfl
  have hInt4 : (17990876190625000000 : Int) * 1099511627776 < ((99047016547 : Int)+1) * 199715026812282446963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89827393194193343723 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P07AtanRatio) = N3.frac (99047016547) 1099511627776 := root129_rdn_cert (99047016547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99047016547 : Int) * 1099511627776 = (99047016547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P07AtanRatio) = q11EdgeS001G025082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P07AtanUp_exact : rup q11EdgeS001G025082P07AtanRatio = q11EdgeS001G025082P07AtanUp := by
  have hBridge1 : q11EdgeS001G025082P07AtanRatio = N3.frac (17990876190625000000) (199715026812282446963) := rfl
  have hInt2 : 0 < (199715026812282446963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99047016548 : Int)-1) * 199715026812282446963 < (17990876190625000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109887633618089103238 rfl
  have hInt4 : (17990876190625000000 : Int) * 1099511627776 ≤ (99047016548 : Int) * 199715026812282446963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89827393194193343724 rfl
  have hBridge5 : (rup q11EdgeS001G025082P07AtanRatio) = N3.frac (99047016548) 1099511627776 := root129_rup_cert (99047016548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P07AtanUp = N3.frac (24761754137) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99047016548 : Int) * 274877906944 = (24761754137 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P07AtanRatio) = q11EdgeS001G025082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P07AtanH0 : Rat := ((8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G025082P07AtanH1 : Rat := ((2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G025082P07AtanH2 : Rat := ((1217372308892561115020633220504547144895638932042448790639941182677586663613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G025082P07AtanH3 : Rat := ((143781510063252412355041562562016934535005684962159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G025082P07AtanH4 : Rat := ((13209891212379165695539055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P07AtanP1 : Rat := ((9810311486861691803209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P07AtanP2 : Rat := ((96242211469250458185569121480865577982697681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P07AtanP3 : Rat := ((944166072697759830494411800480237419536444805461912739343192658329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P07AtanP4 : Rat := ((9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P07AtanP5 : Rat := ((90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P07AtanP6 : Rat := ((891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P07AtanH6_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 6 0 = q11EdgeS001G025082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P07AtanH5_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 5 1 = q11EdgeS001G025082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9810311486861691803209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH6)) = q11EdgeS001G025082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 5 0 q11EdgeS001G025082P07AtanH6 q11EdgeS001G025082P07AtanH5 q11EdgeS001G025082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_854062ae974e72c9 : q11EdgeS001G025082P07AtanH4 = N3.frac (13209891212379165695539055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanH4_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 4 2 = q11EdgeS001G025082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH4 = N3.frac (13209891212379165695539055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_854062ae974e72c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9810311486861691803209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9810311486861691803209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH5) = N3.frac (-9810311486861691803209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9810311486861691803209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209891212379165695539055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH5)) = N3.frac (13209891212379165695539055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209891212379165695539055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209891212379165695539055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH5)) = q11EdgeS001G025082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 4 1 q11EdgeS001G025082P07AtanH5 q11EdgeS001G025082P07AtanH4 q11EdgeS001G025082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c498c70c2f0e9b23 : q11EdgeS001G025082P07AtanH3 = N3.frac (143781510063252412355041562562016934535005684962159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanH3_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 3 3 = q11EdgeS001G025082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH3 = N3.frac (143781510063252412355041562562016934535005684962159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c498c70c2f0e9b23
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH4 = N3.frac (13209891212379165695539055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_854062ae974e72c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9810311486861691803209 : Int) * (13209891212379165695539055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-129593147500996649589033696699297772990233827495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH4) = N3.frac (-129593147500996649589033696699297772990233827495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-129593147500996649589033696699297772990233827495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143781510063252412355041562562016934535005684962159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH4)) = N3.frac (143781510063252412355041562562016934535005684962159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143781510063252412355041562562016934535005684962159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143781510063252412355041562562016934535005684962159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH4)) = q11EdgeS001G025082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 3 2 q11EdgeS001G025082P07AtanH4 q11EdgeS001G025082P07AtanH3 q11EdgeS001G025082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_82e1e6c02edae2f0 : q11EdgeS001G025082P07AtanH2 = N3.frac (1217372308892561115020633220504547144895638932042448790639941182677586663613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanH2_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 2 4 = q11EdgeS001G025082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH2 = N3.frac (1217372308892561115020633220504547144895638932042448790639941182677586663613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e1e6c02edae2f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH3 = N3.frac (143781510063252412355041562562016934535005684962159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c498c70c2f0e9b23
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9810311486861691803209 : Int) * (143781510063252412355041562562016934535005684962159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1410541399771845076118389502059077314561481698471029467666382963639768231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH3) = N3.frac (-1410541399771845076118389502059077314561481698471029467666382963639768231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1410541399771845076118389502059077314561481698471029467666382963639768231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217372308892561115020633220504547144895638932042448790639941182677586663613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH3)) = N3.frac (1217372308892561115020633220504547144895638932042448790639941182677586663613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217372308892561115020633220504547144895638932042448790639941182677586663613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217372308892561115020633220504547144895638932042448790639941182677586663613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH3)) = q11EdgeS001G025082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 2 3 q11EdgeS001G025082P07AtanH3 q11EdgeS001G025082P07AtanH2 q11EdgeS001G025082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b8f99087b7c6d0a : q11EdgeS001G025082P07AtanH1 = N3.frac (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanH1_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 1 5 = q11EdgeS001G025082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH1 = N3.frac (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b8f99087b7c6d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH2 = N3.frac (1217372308892561115020633220504547144895638932042448790639941182677586663613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_82e1e6c02edae2f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9810311486861691803209 : Int) * (1217372308892561115020633220504547144895638932042448790639941182677586663613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11942801545716031986670219943157294665815765028393884521853664982524924919562181885955056076934117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH2) = N3.frac (-11942801545716031986670219943157294665815765028393884521853664982524924919562181885955056076934117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11942801545716031986670219943157294665815765028393884521853664982524924919562181885955056076934117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH2)) = N3.frac (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH2)) = q11EdgeS001G025082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 1 4 q11EdgeS001G025082P07AtanH2 q11EdgeS001G025082P07AtanH1 q11EdgeS001G025082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0219a6c3df823028 : q11EdgeS001G025082P07AtanH0 = N3.frac (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanH0_exact : hsum (-q11EdgeS001G025082P07AtanDown ^ 2) 0 6 = q11EdgeS001G025082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge8 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (-9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P07AtanH0 = N3.frac (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0219a6c3df823028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P07AtanH1 = N3.frac (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b8f99087b7c6d0a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9810311486861691803209 : Int) * (2455122224942935113179579850682675397700307958293540064766979392052138858357077653390566154334811163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24085513765007110732487912064607210058240706682085124633341255548319540073744916088254366870271401884298086240965972422067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH1) = N3.frac (-24085513765007110732487912064607210058240706682085124633341255548319540073744916088254366870271401884298086240965972422067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24085513765007110732487912064607210058240706682085124633341255548319540073744916088254366870271401884298086240965972422067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH1)) = N3.frac (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P07AtanDown ^ 2)) * q11EdgeS001G025082P07AtanH1)) = q11EdgeS001G025082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P07AtanDown ^ 2) 0 5 q11EdgeS001G025082P07AtanH1 q11EdgeS001G025082P07AtanH0 q11EdgeS001G025082P07AtanH1_exact hBridge33
theorem q11EdgeS001G025082P07AtanP0_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dc3f68e1c587926f : q11EdgeS001G025082P07AtanP1 = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP1_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP1 = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc3f68e1c587926f
  have hBridge2 : q11EdgeS001G025082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP0 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9810311486861691803209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9810311486861691803209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP0 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 0 q11EdgeS001G025082P07AtanP0 q11EdgeS001G025082P07AtanP1 q11EdgeS001G025082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d94d7f7d5b052915 : q11EdgeS001G025082P07AtanP2 = N3.frac (96242211469250458185569121480865577982697681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP2_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP2 = N3.frac (96242211469250458185569121480865577982697681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d94d7f7d5b052915
  have hBridge2 : q11EdgeS001G025082P07AtanP1 = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dc3f68e1c587926f
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9810311486861691803209 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (96242211469250458185569121480865577982697681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP1 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (96242211469250458185569121480865577982697681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96242211469250458185569121480865577982697681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (96242211469250458185569121480865577982697681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP1 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 1 q11EdgeS001G025082P07AtanP1 q11EdgeS001G025082P07AtanP2 q11EdgeS001G025082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1f53b3c23e539192 : q11EdgeS001G025082P07AtanP3 = N3.frac (944166072697759830494411800480237419536444805461912739343192658329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP3_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP3 = N3.frac (944166072697759830494411800480237419536444805461912739343192658329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f53b3c23e539192
  have hBridge2 : q11EdgeS001G025082P07AtanP2 = N3.frac (96242211469250458185569121480865577982697681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d94d7f7d5b052915
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96242211469250458185569121480865577982697681 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (944166072697759830494411800480237419536444805461912739343192658329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP2 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (944166072697759830494411800480237419536444805461912739343192658329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (944166072697759830494411800480237419536444805461912739343192658329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (944166072697759830494411800480237419536444805461912739343192658329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP2 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 2 q11EdgeS001G025082P07AtanP2 q11EdgeS001G025082P07AtanP3 q11EdgeS001G025082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b1221e8d21c167d3 : q11EdgeS001G025082P07AtanP4 = N3.frac (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP4_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP4 = N3.frac (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1221e8d21c167d3
  have hBridge2 : q11EdgeS001G025082P07AtanP3 = N3.frac (944166072697759830494411800480237419536444805461912739343192658329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1f53b3c23e539192
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (944166072697759830494411800480237419536444805461912739343192658329 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP3 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP3 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 3 q11EdgeS001G025082P07AtanP3 q11EdgeS001G025082P07AtanP4 q11EdgeS001G025082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a3c45989260ae349 : q11EdgeS001G025082P07AtanP5 = N3.frac (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP5_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP5 = N3.frac (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3c45989260ae349
  have hBridge2 : q11EdgeS001G025082P07AtanP4 = N3.frac (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b1221e8d21c167d3
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9262563268491924437280433596658749363239009384836834251619823832450706746948606242777761 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP4 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP4 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 4 q11EdgeS001G025082P07AtanP4 q11EdgeS001G025082P07AtanP5 q11EdgeS001G025082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_56173960e650e120 : q11EdgeS001G025082P07AtanP6 = N3.frac (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanP6_exact : (q11EdgeS001G025082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P07AtanP6 = N3.frac (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_56173960e650e120
  have hBridge2 : q11EdgeS001G025082P07AtanP5 = N3.frac (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a3c45989260ae349
  have hBridge3 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99047016547 : Int) * (99047016547 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9810311486861691803209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P07AtanDown ^ 2) = (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanDown) := pow_two q11EdgeS001G025082P07AtanDown
  have hBridge10 : (q11EdgeS001G025082P07AtanDown ^ 2) = N3.frac (9810311486861691803209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (90868630830669503050460579498776369550497103067562791828215097377309047955722969861598580255451329309133635049 : Int) * (9810311486861691803209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P07AtanP5 * (q11EdgeS001G025082P07AtanDown ^ 2)) = N3.frac (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P07AtanP5 * (q11EdgeS001G025082P07AtanDown ^ 2)) = q11EdgeS001G025082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P07AtanDown ^ 2) 5 q11EdgeS001G025082P07AtanP5 q11EdgeS001G025082P07AtanP6 q11EdgeS001G025082P07AtanP5_exact hBridge19
def q11EdgeS001G025082P07AtanSeries : QI := ⟨((13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Rat) / (45045 * 2 ^ 520)), ((13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P07AtanShifted : QI := ⟨((13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Rat) / (45045 * 2 ^ 520)), ((13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G025082P07AtanPositive : QI := ⟨((4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G025082P07AtanValue : QI := ⟨((407082107881 : Rat) / 274877906944), ((814164215763 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3d2d7e3032c9cf57 : q11EdgeS001G025082P07AtanSeries.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_355d672abd6ae9a7 : q11EdgeS001G025082P07AtanSeries.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanSeries_exact : atser q11EdgeS001G025082P07AtanRatio = q11EdgeS001G025082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P07AtanRatio q11EdgeS001G025082P07AtanDown q11EdgeS001G025082P07AtanUp q11EdgeS001G025082P07AtanH0 q11EdgeS001G025082P07AtanP6 q11EdgeS001G025082P07AtanSeries
    q11EdgeS001G025082P07AtanDown_exact q11EdgeS001G025082P07AtanUp_exact q11EdgeS001G025082P07AtanH0_exact q11EdgeS001G025082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07AtanDown = N3.frac (99047016547) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P07AtanUp = N3.frac (24761754137) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082P07AtanH0 = N3.frac (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0219a6c3df823028
  have hBridge7 : q11EdgeS001G025082P07AtanP6 = N3.frac (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_56173960e650e120
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99047016547 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99047016547 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (99047016547 : Int) * (8923410313806131152425272018925828934494189865471174347324893414865024470214609823303466782245406184041106404644604092125773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (883837169007226334804318096839522675640537402680683109531010643247147414472906367809887220583525592125455593389021779167045350736165831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) = N3.frac (883837169007226334804318096839522675640537402680683109531010643247147414472906367809887220583525592125455593389021779167045350736165831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99047016547 : Int) * (891449572833511501201457996271337244012894094520443500223184416126512385954724830840310363292648631818996304434660306992925733072241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) = N3.frac (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat)) = N3.frac (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((883837169007226334804318096839522675640537402680683109531010643247147414472906367809887220583525592125455593389021779167045350736165831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) - ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat))) = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((883837169007226334804318096839522675640537402680683109531010643247147414472906367809887220583525592125455593389021779167045350736165831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (88295420591256895335615620537212604309562498061324949396384345057115205937058080713071996467662550439233037674271648907052414895548359473371827 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13890416461323456048914377429684217437063191417920824208101206433307225838480563344234456348249065023242202710078054538005268647987648195008495817133786299719883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) + ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat))) = N3.frac (13890416461323456048914377429684217437063191417920824208101206433307225838480563344234456348249065023242202710078054538005268647987648195008495817133786299719883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24761754137 : Int) * 1099511627776 - (99047016547 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P07AtanUp - q11EdgeS001G025082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13890416461323456048914377429684217437063191417920824208101206433307225838480563344234456348249065023242202710078054538005268647987648195008495817133786299719883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) + ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P07AtanUp - q11EdgeS001G025082P07AtanDown)) = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P07AtanSeries.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d2d7e3032c9cf57
  have hBridge52 : q11EdgeS001G025082P07AtanSeries.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_355d672abd6ae9a7
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) - ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat))) = q11EdgeS001G025082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanH0) + ((q11EdgeS001G025082P07AtanDown * q11EdgeS001G025082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P07AtanUp - q11EdgeS001G025082P07AtanDown)) = q11EdgeS001G025082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7916356447fb2a43 : q11EdgeS001G025082P07AtanShifted.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17ac92fc9a1b02cd : q11EdgeS001G025082P07AtanShifted.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanShifted_exact : atanS q11EdgeS001G025082P07AtanReduced = q11EdgeS001G025082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P07AtanReduced q11EdgeS001G025082P07AtanRatio q11EdgeS001G025082P07AtanIndex q11EdgeS001G025082P07AtanSeries q11EdgeS001G025082P07AtanShifted
    q11EdgeS001G025082P07AtanIndex_exact q11EdgeS001G025082P07AtanRatio_exact q11EdgeS001G025082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07AtanSeries.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3d2d7e3032c9cf57
  have hBridge5 : q11EdgeS001G025082P07AtanSeries.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_355d672abd6ae9a7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P07AtanSeries.lo) = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P07AtanSeries.hi) = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P07AtanShifted.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7916356447fb2a43
  have hBridge17 : q11EdgeS001G025082P07AtanShifted.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17ac92fc9a1b02cd
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P07AtanSeries.lo) = q11EdgeS001G025082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P07AtanSeries.hi) = q11EdgeS001G025082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2552cf5f7d8dd0e5 : q11EdgeS001G025082P07AtanPositive.lo = N3.frac (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad843b55d2246499 : q11EdgeS001G025082P07AtanPositive.hi = N3.frac (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P07AtanPositive_exact : atanP q11EdgeS001G025082P07AtanMagnitude = q11EdgeS001G025082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P07AtanMagnitude q11EdgeS001G025082P07AtanReduced q11EdgeS001G025082P07AtanShifted q11EdgeS001G025082P07AtanPositive
    q11EdgeS001G025082P07AtanReduced_exact q11EdgeS001G025082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07AtanMagnitude = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17990876190625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17990876190624999999 rfl
  have hInt7 : (1 : Int) * 17990876190625000000 < (199715026812282446963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181724150621657446962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P07AtanShifted.lo = N3.frac (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7916356447fb2a43
  have hBridge24 : q11EdgeS001G025082P07AtanShifted.hi = N3.frac (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17ac92fc9a1b02cd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13890416461464075212363361299746801484279224594163269811437550058797676563726888214209592690607384211654697705918948942117632409315973649072969357945408140697803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P07AtanShifted.hi) = N3.frac (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13890416461322844161649680019399541620812868534572958939989641451407908894969317535857312535749723434306681808603510653054185945460722321773269667002635832958773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P07AtanShifted.lo) = N3.frac (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P07AtanPositive.lo = N3.frac (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2552cf5f7d8dd0e5
  have hBridge46 : q11EdgeS001G025082P07AtanPositive.hi = N3.frac (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad843b55d2246499
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P07AtanShifted.hi) = q11EdgeS001G025082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P07AtanShifted.lo) = q11EdgeS001G025082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P07AtanValue_exact : atanI q11EdgeS001G025082P07AtanArgument = q11EdgeS001G025082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P07AtanArgument q11EdgeS001G025082P07AtanMagnitude q11EdgeS001G025082P07AtanPositive q11EdgeS001G025082P07AtanValue
    q11EdgeS001G025082P07AtanMagnitude_exact q11EdgeS001G025082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07AtanArgument = N3.frac (199715026812282446963) (17990876190625000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17990876190625000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17990876190624999999 rfl
  have hInt7 : (0 : Int) * 17990876190625000000 ≤ (199715026812282446963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199715026812282446963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P07AtanPositive.lo = N3.frac (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2552cf5f7d8dd0e5
  have hBridge10 : q11EdgeS001G025082P07AtanPositive.hi = N3.frac (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad843b55d2246499
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628328431524 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1194742156877478449576796664760067042433644201006547248643653814869300478485849982906127760076312327485394648796480746789384478024874221512936758792273147840112748749737951232 rfl
  have hInt13 : (4367335927222401906510734447852689343251288315369635933155056807535800657023179797871544327002452594434170507222295744345195249347363791802654706766454187316974362028704593057 : Int) * 1099511627776 < ((1628328431524 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1754255441776155761118085933111917033798328618273649820201843378648506458695121323588210266100094727691839164934038121182819348397313929088806911712995690559887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P07AtanPositive.lo) = N3.frac (1628328431524) 1099511627776 := root129_rdn_cert (1628328431524 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628328431526 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1207574379099111233325943723866094963318271855136435033357603861096144955247306895320093568751062639620802315751265658045816864760877441068940653841537820345878453218101428223 rfl
  have hInt17 : (4367335927225095675040373564270549720562894824832504895731496910878374884340474961877773959124454801608808638265718945718025206255052399312752307528180383573428324216680155999 : Int) * 1099511627776 ≤ (1628328431526 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1741423219554522977368938874005889112913700964143762035487893332421661981933664411174244457425344415556431497979253209926386961661310709532803016663731018054121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G025082P07AtanPositive.hi) = N3.frac (1628328431526) 1099511627776 := root129_rup_cert (1628328431526 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P07AtanValue.lo = N3.frac (407082107881) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G025082P07AtanValue.hi = N3.frac (814164215763) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628328431524 : Int) * 274877906944 = (407082107881 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P07AtanPositive.lo) = q11EdgeS001G025082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628328431526 : Int) * 549755813888 = (814164215763 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P07AtanPositive.hi) = q11EdgeS001G025082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P07 : EV := ⟨⟨((-108578588225 : Rat) / 137438953472), ((-434314352899 : Rat) / 549755813888)⟩, ⟨((8485149939 : Rat) / 34359738368), ((271524798049 : Rat) / 1099511627776)⟩, ⟨((407082107881 : Rat) / 274877906944), ((814164215763 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G025082P07AtU_exact : edge q11EdgeS001G025082P07U q11EdgeS001G025082Y = q11EdgeS001G025082P07 := by
  refine q11Edge082_exact q11EdgeS001G025082P07U q11EdgeS001G025082Y q11EdgeS001G025082P07LogArgument q11EdgeS001G025082P07AtanArgument q11EdgeS001G025082P07LogValue q11EdgeS001G025082P07AtanValue q11EdgeS001G025082P07
    q11EdgeS001G025082P07LogArgument_exact q11EdgeS001G025082P07AtanArgument_exact q11EdgeS001G025082P07LogValue_exact q11EdgeS001G025082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P07U = N3.frac (199715026812282446963) (156645015046829950625) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (156645015046829950625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156645015046829950624 rfl
  have hInt18 : (0 : Int) * 156645015046829950625 ≤ (199715026812282446963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199715026812282446963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P07LogValue.lo = N3.frac (8485149939) (17179869184) := rfl
  have hBridge25 : q11EdgeS001G025082P07LogValue.hi = N3.frac (271524798049) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (8485149939 : Int) * (34359738368 : Int) = (8485149939 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) = N3.frac (8485149939) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (271524798049 : Int) * (1099511627776 : Int) = (271524798049 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) = N3.frac (271524798049) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P07AtanValue.lo = N3.frac (407082107881) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G025082P07AtanValue.hi = N3.frac (814164215763) (549755813888) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((8485149939 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-25874588429 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) - (1 : Rat)) = N3.frac (-25874588429) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5382281733660500371261358080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199715026812282446963 : Int) * (-25874588429 : Int) * (5382281733660500371261358080000 : Int) = (-5167544121854508157268645991127 : Int) * 156645015046829950625 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) - (1 : Rat))) = N3.frac (-5167544121854508157268645991127) (5382281733660500371261358080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (407082107881 : Int) * (1076456346732100074252271616 : Int) = (183094095057643014270390625 : Int) * 250632024074927921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.lo) = N3.frac (183094095057643014270390625) (1076456346732100074252271616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5382281733660500371261358080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5382281733660500371261358080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-5167544121854508157268645991127 : Int) * 1076456346732100074252271616 + (183094095057643014270390625 : Int) * 5382281733660500371261358080000) * (5382281733660500371261358080000 : Int) = (-4252073646566293085916692866127 : Int) * 5382281733660500371261358080000 * 1076456346732100074252271616 := rfl
  have hBridge57 : ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.lo)) = N3.frac (-4252073646566293085916692866127) (5382281733660500371261358080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((271524798049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827986829727 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827986829727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156645015046829950625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172233015477136011880363458560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199715026812282446963 : Int) * (-827986829727 : Int) * (172233015477136011880363458560000 : Int) = (-165361411899144546005784389269101 : Int) * 156645015046829950625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) - (1 : Rat))) = N3.frac (-165361411899144546005784389269101) (172233015477136011880363458560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (814164215763 : Int) * (2152912693464200148504543232 : Int) = (366188190115735800445546875 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.hi) = N3.frac (366188190115735800445546875) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172233015477136011880363458560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172233015477136011880363458560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-165361411899144546005784389269101 : Int) * 2152912693464200148504543232 + (366188190115735800445546875 : Int) * 172233015477136011880363458560000) * (172233015477136011880363458560000 : Int) = (-136066356689885681970140639269101 : Int) * 172233015477136011880363458560000 * 2152912693464200148504543232 := rfl
  have hBridge77 : ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.hi)) = N3.frac (-136066356689885681970140639269101) (172233015477136011880363458560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5382281733660500371261358080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-868628705800 : Int) * 5382281733660500371261358080000 ≤ (-4252073646566293085916692866127 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 963710078615788214828241256448 rfl
  have hInt80 : (-4252073646566293085916692866127 : Int) * 1099511627776 < ((-868628705800 : Int)+1) * 5382281733660500371261358080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4418571655044712156433116823551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.lo))) = N3.frac (-868628705800) 1099511627776 := root129_rdn_cert (-868628705800 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172233015477136011880363458560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-868628705798 : Int)-1) * 172233015477136011880363458560000 < (-136066356689885681970140639269101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117757056391210520285900779290623 rfl
  have hInt84 : (-136066356689885681970140639269101 : Int) * 1099511627776 ≤ (-868628705798 : Int) * 172233015477136011880363458560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54475959085925491594462679269376 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.hi))) = N3.frac (-868628705798) 1099511627776 := root129_rup_cert (-868628705798 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P07.g.lo = N3.frac (-108578588225) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-868628705800 : Int) * 137438953472 = (-108578588225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.lo))) = q11EdgeS001G025082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P07.g.hi = N3.frac (-434314352899) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-868628705798 : Int) * 549755813888 = (-434314352899 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P07AtanValue.hi))) = q11EdgeS001G025082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P07.l.lo = N3.frac (8485149939) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (8485149939 : Int) * 34359738368 = (8485149939 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.lo) = q11EdgeS001G025082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P07.l.hi = N3.frac (271524798049) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (271524798049 : Int) * 1099511627776 = (271524798049 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P07LogValue.hi) = q11EdgeS001G025082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P07.a.lo = N3.frac (407082107881) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407082107881 : Int) * 274877906944 = (407082107881 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G025082P07AtanValue.lo = q11EdgeS001G025082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P07.a.hi = N3.frac (814164215763) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814164215763 : Int) * 549755813888 = (814164215763 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G025082P07AtanValue.hi = q11EdgeS001G025082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P07_exact : edge (q11EdgeS001G025082X - pinnedEdge 7) q11EdgeS001G025082Y = q11EdgeS001G025082P07 := by
  rw [q11EdgeS001G025082P07U_exact]
  exact q11EdgeS001G025082P07AtU_exact

end Li2Lean.P0.Q11Data
end
