/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082P07U : Rat := ((192585829669553303387 : Rat) / 162235665252859705625)
def q11EdgeS003G031082P07LogArgument : Rat := ((41993899782091694662634197347444065671769 : Rat) / 26320411080037950051490261978761656640625)
def q11EdgeS003G031082P07AtanArgument : Rat := ((192585829669553303387 : Rat) / 70032835103125000000)
theorem q11EdgeS003G031082P07U_exact : q11EdgeS003G031082X - pinnedEdge 7 = q11EdgeS003G031082P07U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 32 - (36 : Int) * 1297885322022877645000) * (162235665252859705625 : Int) = (192585829669553303387 : Int) * 1297885322022877645000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G031082X - pinnedEdge 7) = N3.frac (192585829669553303387) (162235665252859705625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082P07U = N3.frac (192585829669553303387) (162235665252859705625) := rfl
  have hInt9 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (192585829669553303387 : Int) * 162235665252859705625 = (192585829669553303387 : Int) * 162235665252859705625 := rfl
  have hBridge12 : (q11EdgeS003G031082X - pinnedEdge 7) = q11EdgeS003G031082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082P07LogArgument_exact : q11EdgeS003G031082P07U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082P07LogArgument := by
  have hBridge1 : q11EdgeS003G031082P07U = N3.frac (192585829669553303387) (162235665252859705625) := rfl
  have hInt2 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (192585829669553303387 : Int) * (192585829669553303387 : Int) * (26320411080037950051490261978761656640625 : Int) = (37089301789510197433249431722444065671769 : Int) * 162235665252859705625 * 162235665252859705625 := rfl
  have hBridge6 : (q11EdgeS003G031082P07U * q11EdgeS003G031082P07U) = N3.frac (37089301789510197433249431722444065671769) (26320411080037950051490261978761656640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07U ^ 2) = (q11EdgeS003G031082P07U * q11EdgeS003G031082P07U) := pow_two q11EdgeS003G031082P07U
  have hBridge8 : (q11EdgeS003G031082P07U ^ 2) = N3.frac (37089301789510197433249431722444065671769) (26320411080037950051490261978761656640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37089301789510197433249431722444065671769 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 26320411080037950051490261978761656640625) * (26320411080037950051490261978761656640625 : Int) = (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082P07U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082P07LogArgument = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := rfl
  have hInt23 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 = (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 := rfl
  have hBridge26 : ((q11EdgeS003G031082P07U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082P07AtanArgument_exact : q11EdgeS003G031082P07U / q11EdgeS003G031082Y = q11EdgeS003G031082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G031082P07U = N3.frac (192585829669553303387) (162235665252859705625) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (192585829669553303387 : Int) * 259577064404575529 * (70032835103125000000 : Int) = (192585829669553303387 : Int) * 162235665252859705625 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082P07U / q11EdgeS003G031082Y) = N3.frac (192585829669553303387) (70032835103125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082P07AtanArgument = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hInt10 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192585829669553303387 : Int) * 70032835103125000000 = (192585829669553303387 : Int) * 70032835103125000000 := rfl
  have hBridge13 : (q11EdgeS003G031082P07U / q11EdgeS003G031082Y) = q11EdgeS003G031082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082P07LogK : Int := 1
def q11EdgeS003G031082P07LogDown : Rat := ((438564399371 : Rat) / 549755813888)
def q11EdgeS003G031082P07LogUp : Rat := ((877128798743 : Rat) / 1099511627776)
def q11EdgeS003G031082P07LogY : Rat := ((-111191414517 : Rat) / 988320213259)
theorem q11EdgeS003G031082P07LogK_exact : logRed q11EdgeS003G031082P07LogArgument = q11EdgeS003G031082P07LogK := by
  have hBridge1 : q11EdgeS003G031082P07LogArgument = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := rfl
  have hInt2 : (26320411080037950051490261978761656640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8662150429405610404262147899801896489829 : Int) * 41993899782091694662634197347444065671769 + (-13820356981648527460892711727757877026780 : Int) * 26320411080037950051490261978761656640625 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082P07LogArgument.num = (41993899782091694662634197347444065671769 : Int) ∧ q11EdgeS003G031082P07LogArgument.den = (26320411080037950051490261978761656640625 : Nat) := N3.canonical hInt2 (8662150429405610404262147899801896489829) (-13820356981648527460892711727757877026780) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 41993899782091694662634197347444065671769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (41993899782091694662634197347444065671769 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 41993899782091694662634197347444065671769 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 26320411080037950051490261978761656640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26320411080037950051490261978761656640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26320411080037950051490261978761656640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41993899782091694662634197347444065671769 : Int) * 1 * (26320411080037950051490261978761656640625 : Int) = (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082P07LogArgument / pow2z (0 : Int)) = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (26320411080037950051490261978761656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26320411080037950051490261978761656640624 rfl
  have hInt41 : (4 : Int) * 26320411080037950051490261978761656640625 < (41993899782091694662634197347444065671769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20700055026123283781941544127285570452806 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G031082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G031082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 41993899782091694662634197347444065671769 : Int) - (Nat.log2 26320411080037950051490261978761656640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G031082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G031082P07LogDown_exact : rdn (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK) = q11EdgeS003G031082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogArgument = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := rfl
  have hInt10 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52640822160075900102980523957523313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41993899782091694662634197347444065671769 : Int) * 1 * (52640822160075900102980523957523313281250 : Int) = (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK) = N3.frac (41993899782091694662634197347444065671769) (52640822160075900102980523957523313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52640822160075900102980523957523313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (877128798742 : Int) * 52640822160075900102980523957523313281250 ≤ (41993899782091694662634197347444065671769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11223003731596416847270468035629227268244 rfl
  have hInt18 : (41993899782091694662634197347444065671769 : Int) * 1099511627776 < ((877128798742 : Int)+1) * 52640822160075900102980523957523313281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41417818428479483255710055921894086013005 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK)) = N3.frac (877128798742) 1099511627776 := root129_rdn_cert (877128798742 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P07LogDown = N3.frac (438564399371) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (877128798742 : Int) * 549755813888 = (438564399371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK)) = q11EdgeS003G031082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P07LogUp_exact : rup (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK) = q11EdgeS003G031082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G031082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G031082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogArgument = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := rfl
  have hInt10 : (26320411080037950051490261978761656640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (52640822160075900102980523957523313281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41993899782091694662634197347444065671769 : Int) * 1 * (52640822160075900102980523957523313281250 : Int) = (41993899782091694662634197347444065671769 : Int) * 26320411080037950051490261978761656640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK) = N3.frac (41993899782091694662634197347444065671769) (52640822160075900102980523957523313281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (52640822160075900102980523957523313281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((877128798743 : Int)-1) * 52640822160075900102980523957523313281250 < (41993899782091694662634197347444065671769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11223003731596416847270468035629227268243 rfl
  have hInt18 : (41993899782091694662634197347444065671769 : Int) * 1099511627776 ≤ (877128798743 : Int) * 52640822160075900102980523957523313281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41417818428479483255710055921894086013006 rfl
  have hBridge19 : (rup (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK)) = N3.frac (877128798743) 1099511627776 := root129_rup_cert (877128798743 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082P07LogUp = N3.frac (877128798743) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (877128798743 : Int) * 1099511627776 = (877128798743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082P07LogArgument / pow2z q11EdgeS003G031082P07LogK)) = q11EdgeS003G031082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082P07LogY_exact : logCoordinate q11EdgeS003G031082P07LogDown = q11EdgeS003G031082P07LogY := by
  have hBridge1 : q11EdgeS003G031082P07LogDown = N3.frac (438564399371) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((438564399371 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-111191414517 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082P07LogDown - (1 : Rat)) = N3.frac (-111191414517) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((438564399371 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (988320213259 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082P07LogDown + (1 : Rat)) = N3.frac (988320213259) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-111191414517 : Int) * 549755813888 * (988320213259 : Int) = (-111191414517 : Int) * 549755813888 * (988320213259 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082P07LogDown - (1 : Rat)) / (q11EdgeS003G031082P07LogDown + (1 : Rat))) = N3.frac (-111191414517) (988320213259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082P07LogDown = ((q11EdgeS003G031082P07LogDown - (1 : Rat)) / (q11EdgeS003G031082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082P07LogDown = N3.frac (-111191414517) (988320213259) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt23 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-111191414517 : Int) * 988320213259 = (-111191414517 : Int) * 988320213259 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082P07LogDown = q11EdgeS003G031082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082P07LogH0 : Rat := ((343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612 : Rat) / 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385)
def q11EdgeS003G031082P07LogH1 : Rat := ((353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729 : Rat) / 1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755)
def q11EdgeS003G031082P07LogH2 : Rat := ((72414299179953383433516611195576979476777036890312407059872996462025659232 : Rat) / 358795341576105732344462131528488322978285658864524610087149341407764559785)
def q11EdgeS003G031082P07LogH3 : Rat := ((10599413430189266219212864543075884015925950633095 : Rat) / 73465161219464532754131314455133761194883965579197)
def q11EdgeS003G031082P07LogH4 : Rat := ((10855817059260089498501492 : Rat) / 96700907549695208700707019)
def q11EdgeS003G031082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P07LogP1 : Rat := ((12363530662291318343289 : Rat) / 976776843936315239401081)
def q11EdgeS003G031082P07LogP2 : Rat := ((152856890437417604783398053231772647651337521 : Rat) / 954093002850188737066640447469269625907583968561)
def q11EdgeS003G031082P07LogP3 : Rat := ((1889850851865517164920676382843071404409541566245061685522684246569 : Rat) / 931935952145729174920680861112956683060482230816947039187400886773414441)
def q11EdgeS003G031082P07LogP4 : Rat := ((23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441 : Rat) / 910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721)
def q11EdgeS003G031082P07LogP5 : Rat := ((288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449 : Rat) / 889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401)
def q11EdgeS003G031082P07LogP6 : Rat := ((3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761 : Rat) / 868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481)
theorem q11EdgeS003G031082P07LogH6_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 6 0 = q11EdgeS003G031082P07LogH6 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082P07LogH5_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 5 1 = q11EdgeS003G031082P07LogH5 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 976776843936315239401081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH6)) = q11EdgeS003G031082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 5 0 q11EdgeS003G031082P07LogH6 q11EdgeS003G031082P07LogH5 q11EdgeS003G031082P07LogH6_exact hBridge32
theorem q11EdgeS003G031082P07LogH4_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 4 2 = q11EdgeS003G031082P07LogH4 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH4 = N3.frac (10855817059260089498501492) (96700907549695208700707019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10744545283299467633411891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (1 : Int) * (10744545283299467633411891 : Int) = (12363530662291318343289 : Int) * 976776843936315239401081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH5) = N3.frac (12363530662291318343289) (10744545283299467633411891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10744545283299467633411891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96700907549695208700707019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10744545283299467633411891 + (12363530662291318343289 : Int) * 9) * (96700907549695208700707019 : Int) = (10855817059260089498501492 : Int) * 9 * 10744545283299467633411891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH5)) = N3.frac (10855817059260089498501492) (96700907549695208700707019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96700907549695208700707019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96700907549695208700707019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10855817059260089498501492 : Int) * 96700907549695208700707019 = (10855817059260089498501492 : Int) * 96700907549695208700707019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH5)) = q11EdgeS003G031082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 4 1 q11EdgeS003G031082P07LogH5 q11EdgeS003G031082P07LogH4 q11EdgeS003G031082P07LogH5_exact hBridge32
theorem q11EdgeS003G031082P07LogH3_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 3 3 = q11EdgeS003G031082P07LogH3 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH3 = N3.frac (10599413430189266219212864543075884015925950633095) (73465161219464532754131314455133761194883965579197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH4 = N3.frac (10855817059260089498501492) (96700907549695208700707019) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96700907549695208700707019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10495023031352076107733044922161965884983423654171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (10855817059260089498501492 : Int) * (10495023031352076107733044922161965884983423654171 : Int) = (14912914119598587354259945844845447277503854132 : Int) * 976776843936315239401081 * 96700907549695208700707019 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH4) = N3.frac (14912914119598587354259945844845447277503854132) (10495023031352076107733044922161965884983423654171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10495023031352076107733044922161965884983423654171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73465161219464532754131314455133761194883965579197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10495023031352076107733044922161965884983423654171 + (14912914119598587354259945844845447277503854132 : Int) * 7) * (73465161219464532754131314455133761194883965579197 : Int) = (10599413430189266219212864543075884015925950633095 : Int) * 7 * 10495023031352076107733044922161965884983423654171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH4)) = N3.frac (10599413430189266219212864543075884015925950633095) (73465161219464532754131314455133761194883965579197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73465161219464532754131314455133761194883965579197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73465161219464532754131314455133761194883965579197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10599413430189266219212864543075884015925950633095 : Int) * 73465161219464532754131314455133761194883965579197 = (10599413430189266219212864543075884015925950633095 : Int) * 73465161219464532754131314455133761194883965579197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH4)) = q11EdgeS003G031082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 3 2 q11EdgeS003G031082P07LogH4 q11EdgeS003G031082P07LogH3 q11EdgeS003G031082P07LogH4_exact hBridge32
theorem q11EdgeS003G031082P07LogH2_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 2 4 = q11EdgeS003G031082P07LogH2 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH2 = N3.frac (72414299179953383433516611195576979476777036890312407059872996462025659232) (358795341576105732344462131528488322978285658864524610087149341407764559785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH3 = N3.frac (10599413430189266219212864543075884015925950633095) (73465161219464532754131314455133761194883965579197) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (73465161219464532754131314455133761194883965579197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71759068315221146468892426305697664595657131772904922017429868281552911957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (10599413430189266219212864543075884015925950633095 : Int) * (71759068315221146468892426305697664595657131772904922017429868281552911957 : Int) = (131046172946447392924836977975862976223981023481497008488625636094549455 : Int) * 976776843936315239401081 * 73465161219464532754131314455133761194883965579197 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH3) = N3.frac (131046172946447392924836977975862976223981023481497008488625636094549455) (71759068315221146468892426305697664595657131772904922017429868281552911957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71759068315221146468892426305697664595657131772904922017429868281552911957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (358795341576105732344462131528488322978285658864524610087149341407764559785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71759068315221146468892426305697664595657131772904922017429868281552911957 + (131046172946447392924836977975862976223981023481497008488625636094549455 : Int) * 5) * (358795341576105732344462131528488322978285658864524610087149341407764559785 : Int) = (72414299179953383433516611195576979476777036890312407059872996462025659232 : Int) * 5 * 71759068315221146468892426305697664595657131772904922017429868281552911957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH3)) = N3.frac (72414299179953383433516611195576979476777036890312407059872996462025659232) (358795341576105732344462131528488322978285658864524610087149341407764559785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (358795341576105732344462131528488322978285658864524610087149341407764559785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (358795341576105732344462131528488322978285658864524610087149341407764559785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72414299179953383433516611195576979476777036890312407059872996462025659232 : Int) * 358795341576105732344462131528488322978285658864524610087149341407764559785 = (72414299179953383433516611195576979476777036890312407059872996462025659232 : Int) * 358795341576105732344462131528488322978285658864524610087149341407764559785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH3)) = q11EdgeS003G031082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 2 3 q11EdgeS003G031082P07LogH3 q11EdgeS003G031082P07LogH2 q11EdgeS003G031082P07LogH3_exact hBridge32
theorem q11EdgeS003G031082P07LogH1_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 1 5 = q11EdgeS003G031082P07LogH1 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH1 = N3.frac (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729) (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH2 = N3.frac (72414299179953383433516611195576979476777036890312407059872996462025659232) (358795341576105732344462131528488322978285658864524610087149341407764559785) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (358795341576105732344462131528488322978285658864524610087149341407764559785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (72414299179953383433516611195576979476777036890312407059872996462025659232 : Int) * (350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585 : Int) = (895296408299690725478463471944950702191234647756524015879889308422395745305660845032474308094048 : Int) * 976776843936315239401081 * 358795341576105732344462131528488322978285658864524610087149341407764559785 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH2) = N3.frac (895296408299690725478463471944950702191234647756524015879889308422395745305660845032474308094048) (350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585 + (895296408299690725478463471944950702191234647756524015879889308422395745305660845032474308094048 : Int) * 3) * (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 : Int) = (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729 : Int) * 3 * 350462981363760747617450779231508742924089419031565666895195307827978883961344674006989681018127585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH2)) = N3.frac (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729) (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729 : Int) * 1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 = (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729 : Int) * 1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH2)) = q11EdgeS003G031082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 1 4 q11EdgeS003G031082P07LogH2 q11EdgeS003G031082P07LogH1 q11EdgeS003G031082P07LogH2_exact hBridge32
theorem q11EdgeS003G031082P07LogH0_exact : hsum (q11EdgeS003G031082P07LogY ^ 2) 0 6 = q11EdgeS003G031082P07LogH0 := by
  have hBridge1 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt2 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge6 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge8 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082P07LogH0 = N3.frac (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612) (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082P07LogH1 = N3.frac (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729) (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755) := rfl
  have hInt19 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12363530662291318343289 : Int) * (353148870588659819793886169647343595030663122974835238942834975753246071197261656542087103942409729 : Int) * (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) = (1455388963292148138474458671821940824134542828192043415069310854325949162730579890473380403188016103427148446906238486227 : Int) * 976776843936315239401081 * 1051388944091282242852352337694526228772268257094697000685585923483936651884034022020969043054382755 := rfl
  have hBridge23 : ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH1) = N3.frac (1455388963292148138474458671821940824134542828192043415069310854325949162730579890473380403188016103427148446906238486227) (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 + (1455388963292148138474458671821940824134542828192043415069310854325949162730579890473380403188016103427148446906238486227 : Int) * 1) * (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) = (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612 : Int) * 1 * 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH1)) = N3.frac (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612) (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612 : Int) * 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 = (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612 : Int) * 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082P07LogY ^ 2) * q11EdgeS003G031082P07LogH1)) = q11EdgeS003G031082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 0 5 q11EdgeS003G031082P07LogH1 q11EdgeS003G031082P07LogH0 q11EdgeS003G031082P07LogH1_exact hBridge32
theorem q11EdgeS003G031082P07LogP0_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P07LogP0 := by
  have hBridge1 : q11EdgeS003G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082P07LogP1_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P07LogP1 := by
  have hBridge1 : q11EdgeS003G031082P07LogP1 = N3.frac (12363530662291318343289) (976776843936315239401081) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12363530662291318343289 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 1 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP0 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12363530662291318343289 : Int) * 976776843936315239401081 = (12363530662291318343289 : Int) * 976776843936315239401081 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP0 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 0 q11EdgeS003G031082P07LogP0 q11EdgeS003G031082P07LogP1 q11EdgeS003G031082P07LogP0_exact hBridge19
theorem q11EdgeS003G031082P07LogP2_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P07LogP2 := by
  have hBridge1 : q11EdgeS003G031082P07LogP2 = N3.frac (152856890437417604783398053231772647651337521) (954093002850188737066640447469269625907583968561) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP1 = N3.frac (12363530662291318343289) (976776843936315239401081) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (954093002850188737066640447469269625907583968561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12363530662291318343289 : Int) * (12363530662291318343289 : Int) * (954093002850188737066640447469269625907583968561 : Int) = (152856890437417604783398053231772647651337521 : Int) * 976776843936315239401081 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP1 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (152856890437417604783398053231772647651337521) (954093002850188737066640447469269625907583968561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (954093002850188737066640447469269625907583968561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954093002850188737066640447469269625907583968561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (152856890437417604783398053231772647651337521 : Int) * 954093002850188737066640447469269625907583968561 = (152856890437417604783398053231772647651337521 : Int) * 954093002850188737066640447469269625907583968561 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP1 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 1 q11EdgeS003G031082P07LogP1 q11EdgeS003G031082P07LogP2 q11EdgeS003G031082P07LogP1_exact hBridge19
theorem q11EdgeS003G031082P07LogP3_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P07LogP3 := by
  have hBridge1 : q11EdgeS003G031082P07LogP3 = N3.frac (1889850851865517164920676382843071404409541566245061685522684246569) (931935952145729174920680861112956683060482230816947039187400886773414441) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP2 = N3.frac (152856890437417604783398053231772647651337521) (954093002850188737066640447469269625907583968561) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (954093002850188737066640447469269625907583968561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (931935952145729174920680861112956683060482230816947039187400886773414441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (152856890437417604783398053231772647651337521 : Int) * (12363530662291318343289 : Int) * (931935952145729174920680861112956683060482230816947039187400886773414441 : Int) = (1889850851865517164920676382843071404409541566245061685522684246569 : Int) * 954093002850188737066640447469269625907583968561 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP2 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (1889850851865517164920676382843071404409541566245061685522684246569) (931935952145729174920680861112956683060482230816947039187400886773414441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (931935952145729174920680861112956683060482230816947039187400886773414441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (931935952145729174920680861112956683060482230816947039187400886773414441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1889850851865517164920676382843071404409541566245061685522684246569 : Int) * 931935952145729174920680861112956683060482230816947039187400886773414441 = (1889850851865517164920676382843071404409541566245061685522684246569 : Int) * 931935952145729174920680861112956683060482230816947039187400886773414441 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP2 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 2 q11EdgeS003G031082P07LogP2 q11EdgeS003G031082P07LogP3 q11EdgeS003G031082P07LogP2_exact hBridge19
theorem q11EdgeS003G031082P07LogP4_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P07LogP4 := by
  have hBridge1 : q11EdgeS003G031082P07LogP4 = N3.frac (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441) (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP3 = N3.frac (1889850851865517164920676382843071404409541566245061685522684246569) (931935952145729174920680861112956683060482230816947039187400886773414441) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (931935952145729174920680861112956683060482230816947039187400886773414441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1889850851865517164920676382843071404409541566245061685522684246569 : Int) * (12363530662291318343289 : Int) * (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 : Int) = (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441 : Int) * 931935952145729174920680861112956683060482230816947039187400886773414441 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP3 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441) (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441 : Int) * 910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 = (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441 : Int) * 910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP3 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 3 q11EdgeS003G031082P07LogP3 q11EdgeS003G031082P07LogP4 q11EdgeS003G031082P07LogP3_exact hBridge19
theorem q11EdgeS003G031082P07LogP5_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P07LogP5 := by
  have hBridge1 : q11EdgeS003G031082P07LogP5 = N3.frac (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449) (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP4 = N3.frac (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441) (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23365228954196689588212861072571447673623921824839242533383601793804278089416740262425441 : Int) * (12363530662291318343289 : Int) * (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 : Int) = (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449 : Int) * 910293458087690253551820205796126604997634854627443290636870929423321776522973179238934236410721 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP4 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449) (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449 : Int) * 889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 = (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449 : Int) * 889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP4 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 4 q11EdgeS003G031082P07LogP4 q11EdgeS003G031082P07LogP5 q11EdgeS003G031082P07LogP4_exact hBridge19
theorem q11EdgeS003G031082P07LogP6_exact : (q11EdgeS003G031082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P07LogP6 := by
  have hBridge1 : q11EdgeS003G031082P07LogP6 = N3.frac (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761) (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481) := rfl
  have hBridge2 : q11EdgeS003G031082P07LogP5 = N3.frac (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449) (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401) := rfl
  have hBridge3 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hInt4 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge8 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge10 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge9.trans hBridge8
  have hInt11 : (889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (288876724606667685092270615328169666808522159873455442371193737169276367935369396808316393269924544569005215449 : Int) * (12363530662291318343289 : Int) * (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 : Int) = (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761 : Int) * 889153571046768540160830070696762876317744863163293326794095451601025904392337749593726868885182863106320717751167389401 * 976776843936315239401081 := rfl
  have hBridge15 : (q11EdgeS003G031082P07LogP5 * (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761) (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761 : Int) * 868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 = (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761 : Int) * 868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 := rfl
  have hBridge19 : (q11EdgeS003G031082P07LogP5 * (q11EdgeS003G031082P07LogY ^ 2)) = q11EdgeS003G031082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07LogY ^ 2) 5 q11EdgeS003G031082P07LogP5 q11EdgeS003G031082P07LogP6 q11EdgeS003G031082P07LogP5_exact hBridge19
def q11EdgeS003G031082P07LogPositive : QI := ⟨((513669445969 : Rat) / 1099511627776), ((256834722987 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P07LogPositive_exact : logPos q11EdgeS003G031082P07LogArgument q11EdgeS003G031082P07LogK = q11EdgeS003G031082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082P07LogArgument q11EdgeS003G031082P07LogK q11EdgeS003G031082P07LogDown q11EdgeS003G031082P07LogUp q11EdgeS003G031082P07LogY q11EdgeS003G031082P07LogH0 q11EdgeS003G031082P07LogP6 q11EdgeS003G031082P07LogPositive
    q11EdgeS003G031082P07LogDown_exact q11EdgeS003G031082P07LogUp_exact q11EdgeS003G031082P07LogY_exact q11EdgeS003G031082P07LogH0_exact q11EdgeS003G031082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07LogDown = N3.frac (438564399371) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G031082P07LogUp = N3.frac (877128798743) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G031082P07LogY = N3.frac (-111191414517) (988320213259) := rfl
  have hBridge7 : q11EdgeS003G031082P07LogH0 = N3.frac (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612) (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385) := rfl
  have hBridge8 : q11EdgeS003G031082P07LogP6 = N3.frac (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761) (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (438564399371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438564399370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (988320213259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988320213258 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-111191414517 : Int) * 1 < (0 : Int) * 988320213259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111191414516 rfl
  have hBridge16 : q11EdgeS003G031082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082P07LogY) = N3.frac (111191414517) (988320213259) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-111191414517) (988320213259))
  have hInt18 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-111191414517 : Int) * (343779513816298036100394035890075648206466315146059974230796059720720922353780613484058224923983418399360624781105683405612 : Int) * (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) = (-38225330423200723522451943471687976446212663647203109994038782903296967331513791515984477658885861090077951877804024433137972136069404 : Int) * 988320213259 * 342324124853005887961919577218253707382331772317867930815726748866394973191050033593584844520795402295933476334199444919385 := rfl
  have hBridge22 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0) = N3.frac (-38225330423200723522451943471687976446212663647203109994038782903296967331513791515984477658885861090077951877804024433137972136069404) (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38225330423200723522451943471687976446212663647203109994038782903296967331513791515984477658885861090077951877804024433137972136069404 : Int) * (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) = (-76450660846401447044903886943375952892425327294406219988077565806593934663027583031968955317771722180155903755608048866275944272138808 : Int) * 1 * 338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) = N3.frac (-76450660846401447044903886943375952892425327294406219988077565806593934663027583031968955317771722180155903755608048866275944272138808) (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (858360670169420704677897210410991481573969663634830085678463252813252196182054295875152746981397628802738669074935250498998722258169142768189045938630155579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111191414517 : Int) * (3571536242296820903110015181995485906682146402889294209247806788394054232610339263793975678894392525190015763755508039141403188271761 : Int) * (858360670169420704677897210410991481573969663634830085678463252813252196182054295875152746981397628802738669074935250498998722258169142768189045938630155579 : Int) = (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 988320213259 * 868504618901766818748995478002028531588318606971013721919062581022224815812097600577779004133099589588446346357916335353042497575359349547342481 := rfl
  have hBridge32 : ((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) = N3.frac (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437) (858360670169420704677897210410991481573969663634830085678463252813252196182054295875152746981397628802738669074935250498998722258169142768189045938630155579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (988320213259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-111191414517 : Int) * (-111191414517 : Int) * (976776843936315239401081 : Int) = (12363530662291318343289 : Int) * 988320213259 * 988320213259 := rfl
  have hBridge37 : (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) = N3.frac (12363530662291318343289) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082P07LogY ^ 2) = (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogY) := pow_two q11EdgeS003G031082P07LogY
  have hBridge39 : (q11EdgeS003G031082P07LogY ^ 2) = N3.frac (12363530662291318343289) (976776843936315239401081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 976776843936315239401081 - (12363530662291318343289 : Int) * 1) * (976776843936315239401081 : Int) = (964413313274023921057792 : Int) * 1 * 976776843936315239401081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2)) = N3.frac (964413313274023921057792) (976776843936315239401081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (858360670169420704677897210410991481573969663634830085678463252813252196182054295875152746981397628802738669074935250498998722258169142768189045938630155579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (976776843936315239401081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (847495989530414409386441830030378511113456824862562611842511580312987345590525534257580392606578774065251364600250676985595162799008701054958948654491107328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (964413313274023921057792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 976776843936315239401081 * (847495989530414409386441830030378511113456824862562611842511580312987345590525534257580392606578774065251364600250676985595162799008701054958948654491107328 : Int) = (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 858360670169420704677897210410991481573969663634830085678463252813252196182054295875152746981397628802738669074935250498998722258169142768189045938630155579 * (964413313274023921057792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))) = N3.frac (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437) (847495989530414409386441830030378511113456824862562611842511580312987345590525534257580392606578774065251364600250676985595162799008701054958948654491107328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (847495989530414409386441830030378511113456824862562611842511580312987345590525534257580392606578774065251364600250676985595162799008701054958948654491107328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * (423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 : Int) = (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 1 * 847495989530414409386441830030378511113456824862562611842511580312987345590525534257580392606578774065251364600250676985595162799008701054958948654491107328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2)))) = N3.frac (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437) (423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G031082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G031082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((877128798743 : Int) * 549755813888 - (438564399371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (877128798742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (438564399371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (877128798742 : Int) = (1 : Int) * 1099511627776 * (438564399371 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) / q11EdgeS003G031082P07LogDown) = N3.frac (1) (877128798742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76450660846401447044903886943375952892425327294406219988077565806593934663027583031968955317771722180155903755608048866275944272138808 : Int) * 423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 - (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715) * (3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360 : Int) = (-752347297236454072791638135537835173915991708580723373000422560230325072969480230754945579971794731444473526339907566189894571500861386389045782539315927637 : Int) * 338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 * 423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) = N3.frac (-752347297236454072791638135537835173915991708580723373000422560230325072969480230754945579971794731444473526339907566189894571500861386389045782539315927637) (3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-752347297236454072791638135537835173915991708580723373000422560230325072969480230754945579971794731444473526339907566189894571500861386389045782539315927637 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360) * (317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000 : Int) = (148339325366887809011486160120521639466502981638812379911392804538995416498700906371878068308198380301093899794357131292451128582143464514144536282192994284050066592147387 : Int) * 3329448530298056608303878617976487007945723240531495975095581208372450286248493170297637256668702326684916075215270516729123853853248468430195869714072207360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogK : Rat) * L2.lo)) = N3.frac (148339325366887809011486160120521639466502981638812379911392804538995416498700906371878068308198380301093899794357131292451128582143464514144536282192994284050066592147387) (317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76450660846401447044903886943375952892425327294406219988077565806593934663027583031968955317771722180155903755608048866275944272138808 : Int) * 423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 + (397124166779714361189015992555423268672726120846943998882040619381449788916354572020516559799362887535309406977503039022097622684150770196554437 : Int) * 338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715) * (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) = (-5266431080611494851195698369034054458230845400511063737709794081735251042654402138503820056880306298533384766750468928561736666213598966228063893053590505389 : Int) * 338325852078423321217707017427351622067673519865886666119996118270706216402704156951350887671102869657423671559093224957766007263125715 * 423747994765207204693220915015189255556728412431281305921255790156493672795262767128790196303289387032625682300125338492797581399504350527479474327245553664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) = N3.frac (-5266431080611494851195698369034054458230845400511063737709794081735251042654402138503820056880306298533384766750468928561736666213598966228063893053590505389) (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (877128798742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5266431080611494851195698369034054458230845400511063737709794081735251042654402138503820056880306298533384766750468928561736666213598966228063893053590505389 : Int) * 877128798742 + (1 : Int) * 23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520) * (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) = (-5266431080584923907743023410554077232430430730382182189520003187343884559644214595202818674113324755665856420612313309947564309960181348263892493507778086829 : Int) * 23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 * 877128798742 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) / q11EdgeS003G031082P07LogDown)) = N3.frac (-5266431080584923907743023410554077232430430730382182189520003187343884559644214595202818674113324755665856420612313309947564309960181348263892493507778086829) (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5266431080584923907743023410554077232430430730382182189520003187343884559644214595202818674113324755665856420612313309947564309960181348263892493507778086829 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520) * (2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000 : Int) = (1038375277574914664017078161844289997578200007748763078307760076123411891222547740986470866441402202054932624770876712876932003532679732448900732098482344447751727578442211 : Int) * 23306139712086396258127150325835409055620062683720471825669068458607152003739452192083460796680916286794412526506893617103866976972739279011371087998505451520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) / q11EdgeS003G031082P07LogDown)) + ((q11EdgeS003G031082P07LogK : Rat) * L2.hi)) = N3.frac (1038375277574914664017078161844289997578200007748763078307760076123411891222547740986470866441402202054932624770876712876932003532679732448900732098482344447751727578442211) (2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (513669445969 : Int) * 317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000 ≤ (148339325366887809011486160120521639466502981638812379911392804538995416498700906371878068308198380301093899794357131292451128582143464514144536282192994284050066592147387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292311423376156790010268067566024671203093778180249988552174899493418670405606396161662929163519298022578460121084589694159506164004447748640764478968432613170579675021312 rfl
  have hInt115 : (148339325366887809011486160120521639466502981638812379911392804538995416498700906371878068308198380301093899794357131292451128582143464514144536282192994284050066592147387 : Int) * 1099511627776 < ((513669445969 : Int)+1) * 317520955114179287748706685826920223993847202351712796697195168339962986588334385900272107760305626553050620576407481835281739602398726313609683009536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25209531738022497738438618260895552790753424171462808145020268846544316182727989738609178596786328530472160455322892141122233438394278564968918530567567386829420324978687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogK : Rat) * L2.lo))) = N3.frac (513669445969) 1099511627776 := root129_rdn_cert (513669445969 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((513669445974 : Int)-1) * 2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000 < (1038375277574914664017078161844289997578200007748763078307760076123411891222547740986470866441402202054932624770876712876932003532679732448900732098482344447751727578442211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522322156420376500871689693681911822195960711295452241229478327925039354100519392319212192708772680285417850779060183591025704705813042504856112354521773289106142958452735 rfl
  have hInt119 : (1038375277574914664017078161844289997578200007748763078307760076123411891222547740986470866441402202054932624770876712876932003532679732448900732098482344447751727578442211 : Int) * 1099511627776 ≤ (513669445974 : Int) * 2222646685799255014240946800788441567956930416461989576880366178379740906118340701301904754322139385871354344034852372846972177216791084195267781066752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1700324529378878513369257107106529745760969705166537335650887850454701552017821308982692561613366705585936493255792189255946472510978041690411668712230226710893857041547264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) / q11EdgeS003G031082P07LogDown)) + ((q11EdgeS003G031082P07LogK : Rat) * L2.hi))) = N3.frac (513669445974) 1099511627776 := root129_rup_cert (513669445974 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082P07LogPositive.lo = N3.frac (513669445969) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G031082P07LogPositive.hi = N3.frac (256834722987) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (513669445969 : Int) * 1099511627776 = (513669445969 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogK : Rat) * L2.lo))) = q11EdgeS003G031082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (513669445974 : Int) * 549755813888 = (256834722987 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082P07LogY * q11EdgeS003G031082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082P07LogY) * q11EdgeS003G031082P07LogP6) / ((1 : Rat) - (q11EdgeS003G031082P07LogY ^ 2))))) + ((q11EdgeS003G031082P07LogUp - q11EdgeS003G031082P07LogDown) / q11EdgeS003G031082P07LogDown)) + ((q11EdgeS003G031082P07LogK : Rat) * L2.hi))) = q11EdgeS003G031082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082P07LogValue : QI := ⟨((513669445969 : Rat) / 1099511627776), ((256834722987 : Rat) / 549755813888)⟩
theorem q11EdgeS003G031082P07LogValue_exact : logI q11EdgeS003G031082P07LogArgument = q11EdgeS003G031082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082P07LogArgument q11EdgeS003G031082P07LogK q11EdgeS003G031082P07LogPositive q11EdgeS003G031082P07LogValue q11EdgeS003G031082P07LogK_exact q11EdgeS003G031082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07LogArgument = N3.frac (41993899782091694662634197347444065671769) (26320411080037950051490261978761656640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26320411080037950051490261978761656640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26320411080037950051490261978761656640624 rfl
  have hInt7 : (0 : Int) * 26320411080037950051490261978761656640625 < (41993899782091694662634197347444065671769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41993899782091694662634197347444065671768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P07LogPositive.lo = N3.frac (513669445969) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082P07LogPositive.hi = N3.frac (256834722987) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G031082P07LogValue.lo = N3.frac (513669445969) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082P07LogValue.hi = N3.frac (256834722987) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (513669445969 : Int) * 1099511627776 = (513669445969 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082P07LogPositive.lo = q11EdgeS003G031082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256834722987 : Int) * 549755813888 = (256834722987 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G031082P07LogPositive.hi = q11EdgeS003G031082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082P07AtanMagnitude : Rat := ((192585829669553303387 : Rat) / 70032835103125000000)
def q11EdgeS003G031082P07AtanReduced : Rat := ((70032835103125000000 : Rat) / 192585829669553303387)
def q11EdgeS003G031082P07AtanRatio : Rat := ((87545510742946696613 : Rat) / 840376153781338213548)
def q11EdgeS003G031082P07AtanDown : Rat := ((114540740581 : Rat) / 1099511627776)
def q11EdgeS003G031082P07AtanUp : Rat := ((57270370291 : Rat) / 549755813888)
def q11EdgeS003G031082P07AtanIndex : Nat := 1
theorem q11EdgeS003G031082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082P07AtanArgument = q11EdgeS003G031082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082P07AtanArgument = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (70032835103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70032835103124999999 rfl
  have hInt5 : (0 : Int) * 70032835103125000000 ≤ (192585829669553303387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192585829669553303387 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082P07AtanMagnitude = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hInt8 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192585829669553303387 : Int) * 70032835103125000000 = (192585829669553303387 : Int) * 70032835103125000000 := rfl
  have hBridge11 : q11EdgeS003G031082P07AtanArgument = q11EdgeS003G031082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082P07AtanMagnitude = q11EdgeS003G031082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G031082P07AtanMagnitude = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (70032835103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70032835103124999999 rfl
  have hInt5 : (1 : Int) * 70032835103125000000 < (192585829669553303387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122552994566428303386 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (70032835103125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 70032835103125000000 * (192585829669553303387 : Int) = (70032835103125000000 : Int) * 1 * (192585829669553303387 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082P07AtanMagnitude) = N3.frac (70032835103125000000) (192585829669553303387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082P07AtanReduced = N3.frac (70032835103125000000) (192585829669553303387) := rfl
  have hInt14 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (70032835103125000000 : Int) * 192585829669553303387 = (70032835103125000000 : Int) * 192585829669553303387 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082P07AtanMagnitude) = q11EdgeS003G031082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082P07AtanIndex_exact : atIdx q11EdgeS003G031082P07AtanReduced = q11EdgeS003G031082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G031082P07AtanReduced = N3.frac (70032835103125000000) (192585829669553303387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (192585829669553303387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192585829669553303386 rfl
  have hInt12 : (1 : Int) * 192585829669553303387 ≤ (70032835103125000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 367676851155446696613 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G031082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (192585829669553303387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 192585829669553303386 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (70032835103125000000 : Int) * 8 < (3 : Int) * 192585829669553303387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17494808183659910160 rfl
  have hBridge25 : q11EdgeS003G031082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G031082P07AtanIndex]
theorem q11EdgeS003G031082P07AtanRatio_exact : (q11EdgeS003G031082P07AtanReduced - (q11EdgeS003G031082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082P07AtanReduced * ((q11EdgeS003G031082P07AtanIndex : Rat) / 4)) = q11EdgeS003G031082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G031082P07AtanReduced = N3.frac (70032835103125000000) (192585829669553303387) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G031082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G031082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G031082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (770343318678213213548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((70032835103125000000 : Int) * 4 - (1 : Int) * 192585829669553303387) * (770343318678213213548 : Int) = (87545510742946696613 : Int) * 192585829669553303387 * 4 := rfl
  have hBridge16 : (q11EdgeS003G031082P07AtanReduced - ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (87545510742946696613) (770343318678213213548) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70032835103125000000 : Int) * (1 : Int) * (192585829669553303387 : Int) = (17508208775781250000 : Int) * 192585829669553303387 * 4 := rfl
  have hBridge22 : (q11EdgeS003G031082P07AtanReduced * ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (17508208775781250000) (192585829669553303387) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 192585829669553303387 + (17508208775781250000 : Int) * 1) * (192585829669553303387 : Int) = (210094038445334553387 : Int) * 1 * 192585829669553303387 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082P07AtanReduced * ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (210094038445334553387) (192585829669553303387) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (770343318678213213548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (192585829669553303387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (840376153781338213548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (210094038445334553387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (87545510742946696613 : Int) * 192585829669553303387 * (840376153781338213548 : Int) = (87545510742946696613 : Int) * 770343318678213213548 * (210094038445334553387 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P07AtanReduced - ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P07AtanReduced * ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (87545510742946696613) (840376153781338213548) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082P07AtanRatio = N3.frac (87545510742946696613) (840376153781338213548) := rfl
  have hInt35 : (840376153781338213548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (840376153781338213548 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (87545510742946696613 : Int) * 840376153781338213548 = (87545510742946696613 : Int) * 840376153781338213548 := rfl
  have hBridge38 : ((q11EdgeS003G031082P07AtanReduced - ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082P07AtanReduced * ((q11EdgeS003G031082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082P07AtanDown_exact : rdn q11EdgeS003G031082P07AtanRatio = q11EdgeS003G031082P07AtanDown := by
  have hBridge1 : q11EdgeS003G031082P07AtanRatio = N3.frac (87545510742946696613) (840376153781338213548) := rfl
  have hInt2 : 0 < (840376153781338213548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (114540740581 : Int) * 840376153781338213548 ≤ (87545510742946696613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 731794986738208331300 rfl
  have hInt4 : (87545510742946696613 : Int) * 1099511627776 < ((114540740581 : Int)+1) * 840376153781338213548 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108581167043129882247 rfl
  have hBridge5 : (rdn q11EdgeS003G031082P07AtanRatio) = N3.frac (114540740581) 1099511627776 := root129_rdn_cert (114540740581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114540740581 : Int) * 1099511627776 = (114540740581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082P07AtanRatio) = q11EdgeS003G031082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082P07AtanUp_exact : rup q11EdgeS003G031082P07AtanRatio = q11EdgeS003G031082P07AtanUp := by
  have hBridge1 : q11EdgeS003G031082P07AtanRatio = N3.frac (87545510742946696613) (840376153781338213548) := rfl
  have hInt2 : 0 < (840376153781338213548 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((114540740582 : Int)-1) * 840376153781338213548 < (87545510742946696613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 731794986738208331299 rfl
  have hInt4 : (87545510742946696613 : Int) * 1099511627776 ≤ (114540740582 : Int) * 840376153781338213548 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108581167043129882248 rfl
  have hBridge5 : (rup q11EdgeS003G031082P07AtanRatio) = N3.frac (114540740582) 1099511627776 := root129_rup_cert (114540740582 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082P07AtanUp = N3.frac (57270370291) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (114540740582 : Int) * 549755813888 = (57270370291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082P07AtanRatio) = q11EdgeS003G031082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082P07AtanH0 : Rat := ((8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G031082P07AtanH1 : Rat := ((2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G031082P07AtanH2 : Rat := ((1215013143777166440109108338066329358832920251696028930734668420859222702893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G031082P07AtanH3 : Rat := ((143478239630760815814345506101243202339161969975375 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G031082P07AtanH4 : Rat := ((13180107784485325459809887 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082P07AtanP1 : Rat := ((13119581252843940217561 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082P07AtanP2 : Rat := ((172123412249974172016956428623560908012788721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082P07AtanP3 : Rat := ((2258187092530290154659469482319166900798305040747506313371066929481 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082P07AtanP4 : Rat := ((29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082P07AtanP5 : Rat := ((388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082P07AtanP6 : Rat := ((5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082P07AtanH6_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 6 0 = q11EdgeS003G031082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082P07AtanH5_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 5 1 = q11EdgeS003G031082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13119581252843940217561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH6)) = q11EdgeS003G031082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 5 0 q11EdgeS003G031082P07AtanH6 q11EdgeS003G031082P07AtanH5 q11EdgeS003G031082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_10fe6c72ae6883e5 : q11EdgeS003G031082P07AtanH4 = N3.frac (13180107784485325459809887) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanH4_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 4 2 = q11EdgeS003G031082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH4 = N3.frac (13180107784485325459809887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10fe6c72ae6883e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13119581252843940217561 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13119581252843940217561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH5) = N3.frac (-13119581252843940217561) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13119581252843940217561 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13180107784485325459809887 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH5)) = N3.frac (13180107784485325459809887) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13180107784485325459809887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13180107784485325459809887 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH5)) = q11EdgeS003G031082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 4 1 q11EdgeS003G031082P07AtanH5 q11EdgeS003G031082P07AtanH4 q11EdgeS003G031082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_885597c860019bed : q11EdgeS003G031082P07AtanH3 = N3.frac (143478239630760815814345506101243202339161969975375) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanH3_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 3 3 = q11EdgeS003G031082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH3 = N3.frac (143478239630760815814345506101243202339161969975375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_885597c860019bed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH4 = N3.frac (13180107784485325459809887) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_10fe6c72ae6883e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13119581252843940217561 : Int) * (13180107784485325459809887 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-172917494999796155402756048238402372396478825607 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH4) = N3.frac (-172917494999796155402756048238402372396478825607) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-172917494999796155402756048238402372396478825607 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143478239630760815814345506101243202339161969975375 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH4)) = N3.frac (143478239630760815814345506101243202339161969975375) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143478239630760815814345506101243202339161969975375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143478239630760815814345506101243202339161969975375 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH4)) = q11EdgeS003G031082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 3 2 q11EdgeS003G031082P07AtanH4 q11EdgeS003G031082P07AtanH3 q11EdgeS003G031082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a60ef856156991bc : q11EdgeS003G031082P07AtanH2 = N3.frac (1215013143777166440109108338066329358832920251696028930734668420859222702893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanH2_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 2 4 = q11EdgeS003G031082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH2 = N3.frac (1215013143777166440109108338066329358832920251696028930734668420859222702893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a60ef856156991bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH3 = N3.frac (143478239630760815814345506101243202339161969975375) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_885597c860019bed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13119581252843940217561 : Int) * (143478239630760815814345506101243202339161969975375 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1882374422850780058423365989702634527105217767755001448720935327312560375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH3) = N3.frac (-1882374422850780058423365989702634527105217767755001448720935327312560375) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1882374422850780058423365989702634527105217767755001448720935327312560375 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215013143777166440109108338066329358832920251696028930734668420859222702893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH3)) = N3.frac (1215013143777166440109108338066329358832920251696028930734668420859222702893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215013143777166440109108338066329358832920251696028930734668420859222702893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215013143777166440109108338066329358832920251696028930734668420859222702893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH3)) = q11EdgeS003G031082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 2 3 q11EdgeS003G031082P07AtanH3 q11EdgeS003G031082P07AtanH2 q11EdgeS003G031082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5b1a71d20b2954cf : q11EdgeS003G031082P07AtanH1 = N3.frac (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanH1_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 1 5 = q11EdgeS003G031082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH1 = N3.frac (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b1a71d20b2954cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH2 = N3.frac (1215013143777166440109108338066329358832920251696028930734668420859222702893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a60ef856156991bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13119581252843940217561 : Int) * (1215013143777166440109108338066329358832920251696028930734668420859222702893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15940463663057891750237815005301681356006978271704478716781471935785070170832897680468868884103973 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH2) = N3.frac (-15940463663057891750237815005301681356006978271704478716781471935785070170832897680468868884103973) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15940463663057891750237815005301681356006978271704478716781471935785070170832897680468868884103973 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH2)) = N3.frac (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH2)) = q11EdgeS003G031082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 1 4 q11EdgeS003G031082P07AtanH2 q11EdgeS003G031082P07AtanH1 q11EdgeS003G031082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_484fb8ff156a659d : q11EdgeS003G031082P07AtanH0 = N3.frac (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanH0_exact : hsum (-q11EdgeS003G031082P07AtanDown ^ 2) 0 6 = q11EdgeS003G031082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge8 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (-13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082P07AtanH0 = N3.frac (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_484fb8ff156a659d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082P07AtanH1 = N3.frac (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5b1a71d20b2954cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13119581252843940217561 : Int) * (2451124562825593253416012255620531011010116745050229470572051585098878713105806937596052341527641307 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-32157727862831951990114541528628153467782366517182479572604673520307682792539293997652368658044019494541557443724750392227 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH1) = N3.frac (-32157727862831951990114541528628153467782366517182479572604673520307682792539293997652368658044019494541557443724750392227) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-32157727862831951990114541528628153467782366517182479572604673520307682792539293997652368658044019494541557443724750392227 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH1)) = N3.frac (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082P07AtanDown ^ 2)) * q11EdgeS003G031082P07AtanH1)) = q11EdgeS003G031082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082P07AtanDown ^ 2) 0 5 q11EdgeS003G031082P07AtanH1 q11EdgeS003G031082P07AtanH0 q11EdgeS003G031082P07AtanH1_exact hBridge33
theorem q11EdgeS003G031082P07AtanP0_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b79718053ae6199a : q11EdgeS003G031082P07AtanP1 = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP1_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP1 = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b79718053ae6199a
  have hBridge2 : q11EdgeS003G031082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP0 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13119581252843940217561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13119581252843940217561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP0 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 0 q11EdgeS003G031082P07AtanP0 q11EdgeS003G031082P07AtanP1 q11EdgeS003G031082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_568e4d451e76aacb : q11EdgeS003G031082P07AtanP2 = N3.frac (172123412249974172016956428623560908012788721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP2_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP2 = N3.frac (172123412249974172016956428623560908012788721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_568e4d451e76aacb
  have hBridge2 : q11EdgeS003G031082P07AtanP1 = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b79718053ae6199a
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13119581252843940217561 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (172123412249974172016956428623560908012788721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP1 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (172123412249974172016956428623560908012788721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172123412249974172016956428623560908012788721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (172123412249974172016956428623560908012788721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP1 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 1 q11EdgeS003G031082P07AtanP1 q11EdgeS003G031082P07AtanP2 q11EdgeS003G031082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_925c70f9e9ed67d5 : q11EdgeS003G031082P07AtanP3 = N3.frac (2258187092530290154659469482319166900798305040747506313371066929481) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP3_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP3 = N3.frac (2258187092530290154659469482319166900798305040747506313371066929481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_925c70f9e9ed67d5
  have hBridge2 : q11EdgeS003G031082P07AtanP2 = N3.frac (172123412249974172016956428623560908012788721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_568e4d451e76aacb
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172123412249974172016956428623560908012788721 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2258187092530290154659469482319166900798305040747506313371066929481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP2 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (2258187092530290154659469482319166900798305040747506313371066929481) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2258187092530290154659469482319166900798305040747506313371066929481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2258187092530290154659469482319166900798305040747506313371066929481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP2 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 2 q11EdgeS003G031082P07AtanP2 q11EdgeS003G031082P07AtanP3 q11EdgeS003G031082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a8f1ed2f5d0e0c33 : q11EdgeS003G031082P07AtanP4 = N3.frac (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP4_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP4 = N3.frac (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8f1ed2f5d0e0c33
  have hBridge2 : q11EdgeS003G031082P07AtanP3 = N3.frac (2258187092530290154659469482319166900798305040747506313371066929481) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_925c70f9e9ed67d5
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2258187092530290154659469482319166900798305040747506313371066929481 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP3 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP3 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 3 q11EdgeS003G031082P07AtanP3 q11EdgeS003G031082P07AtanP4 q11EdgeS003G031082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c95a64d2fa319cd7 : q11EdgeS003G031082P07AtanP5 = N3.frac (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP5_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP5 = N3.frac (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c95a64d2fa319cd7
  have hBridge2 : q11EdgeS003G031082P07AtanP4 = N3.frac (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8f1ed2f5d0e0c33
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29626469044574558861354011375606456564749664403068071555323180055430732958000887384815841 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP4 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP4 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 4 q11EdgeS003G031082P07AtanP4 q11EdgeS003G031082P07AtanP5 q11EdgeS003G031082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b79703a0dfd9f32 : q11EdgeS003G031082P07AtanP6 = N3.frac (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanP6_exact : (q11EdgeS003G031082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G031082P07AtanP6 = N3.frac (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b79703a0dfd9f32
  have hBridge2 : q11EdgeS003G031082P07AtanP5 = N3.frac (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c95a64d2fa319cd7
  have hBridge3 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (114540740581 : Int) * (114540740581 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13119581252843940217561 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082P07AtanDown ^ 2) = (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanDown) := pow_two q11EdgeS003G031082P07AtanDown
  have hBridge10 : (q11EdgeS003G031082P07AtanDown ^ 2) = N3.frac (13119581252843940217561) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (388686867865161703484633039990537902472411403017354771316839479360541525124053534345334179031385473181459183801 : Int) * (13119581252843940217561 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082P07AtanP5 * (q11EdgeS003G031082P07AtanDown ^ 2)) = N3.frac (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082P07AtanP5 * (q11EdgeS003G031082P07AtanDown ^ 2)) = q11EdgeS003G031082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082P07AtanDown ^ 2) 5 q11EdgeS003G031082P07AtanP5 q11EdgeS003G031082P07AtanP6 q11EdgeS003G031082P07AtanP5_exact hBridge19
def q11EdgeS003G031082P07AtanSeries : QI := ⟨((16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499 : Rat) / (45045 * 2 ^ 520)), ((16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G031082P07AtanShifted : QI := ⟨((5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899 : Rat) / (4295825958251953125 * 2 ^ 520)), ((5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P07AtanPositive : QI := ⟨((18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G031082P07AtanValue : QI := ⟨((671811430915 : Rat) / 549755813888), ((167952857729 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_02c14369a903c39d : q11EdgeS003G031082P07AtanSeries.lo = N3.frac (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4820e6fca925ec6d : q11EdgeS003G031082P07AtanSeries.hi = N3.frac (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanSeries_exact : atser q11EdgeS003G031082P07AtanRatio = q11EdgeS003G031082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082P07AtanRatio q11EdgeS003G031082P07AtanDown q11EdgeS003G031082P07AtanUp q11EdgeS003G031082P07AtanH0 q11EdgeS003G031082P07AtanP6 q11EdgeS003G031082P07AtanSeries
    q11EdgeS003G031082P07AtanDown_exact q11EdgeS003G031082P07AtanUp_exact q11EdgeS003G031082P07AtanH0_exact q11EdgeS003G031082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07AtanDown = N3.frac (114540740581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082P07AtanUp = N3.frac (57270370291) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082P07AtanH0 = N3.frac (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_484fb8ff156a659d
  have hBridge7 : q11EdgeS003G031082P07AtanP6 = N3.frac (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8b79703a0dfd9f32
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (114540740581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114540740581 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (114540740581 : Int) * (8915338099708306311167645389461807991084648205636076992385629996893036327495815445394068780457633566430862933441845314155613 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1021169428470594624958338333754945660314059450933409036879385157786377109993107154293935003498468848793715301331331073578628515698031153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) = N3.frac (1021169428470594624958338333754945660314059450933409036879385157786377109993107154293935003498468848793715301331331073578628515698031153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (114540740581 : Int) * (5099408944870405228814602929210893902262316461051487367663918222875856454259469107313352876184588686293617482282837293260457426929361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) = N3.frac (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat)) = N3.frac (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1021169428470594624958338333754945660314059450933409036879385157786377109993107154293935003498468848793715301331331073578628515698031153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) - ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat))) = N3.frac (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1021169428470594624958338333754945660314059450933409036879385157786377109993107154293935003498468848793715301331331073578628515698031153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (584090077070832015977999380259267705498142758777424405063791425160422013895528343483562401668369185786944830434204830075978273803310701713098741 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16048735147631832488977658575420913884614245219035071729403986192904588572335378045235161730120812089890986754302806781742401721009726324316489854632431990649629 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) + ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat))) = N3.frac (16048735147631832488977658575420913884614245219035071729403986192904588572335378045235161730120812089890986754302806781742401721009726324316489854632431990649629) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((57270370291 : Int) * 1099511627776 - (114540740581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G031082P07AtanUp - q11EdgeS003G031082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((16048735147631832488977658575420913884614245219035071729403986192904588572335378045235161730120812089890986754302806781742401721009726324316489854632431990649629 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) + ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P07AtanUp - q11EdgeS003G031082P07AtanDown)) = N3.frac (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082P07AtanSeries.lo = N3.frac (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02c14369a903c39d
  have hBridge52 : q11EdgeS003G031082P07AtanSeries.hi = N3.frac (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4820e6fca925ec6d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) - ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat))) = q11EdgeS003G031082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanH0) + ((q11EdgeS003G031082P07AtanDown * q11EdgeS003G031082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G031082P07AtanUp - q11EdgeS003G031082P07AtanDown)) = q11EdgeS003G031082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2649377c3db29aa6 : q11EdgeS003G031082P07AtanShifted.lo = N3.frac (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_04e4fda0271fef97 : q11EdgeS003G031082P07AtanShifted.hi = N3.frac (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanShifted_exact : atanS q11EdgeS003G031082P07AtanReduced = q11EdgeS003G031082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082P07AtanReduced q11EdgeS003G031082P07AtanRatio q11EdgeS003G031082P07AtanIndex q11EdgeS003G031082P07AtanSeries q11EdgeS003G031082P07AtanShifted
    q11EdgeS003G031082P07AtanIndex_exact q11EdgeS003G031082P07AtanRatio_exact q11EdgeS003G031082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G031082P07AtanSeries.lo = N3.frac (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02c14369a903c39d
  have hBridge9 : q11EdgeS003G031082P07AtanSeries.hi = N3.frac (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4820e6fca925ec6d
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16048735147627784744743557709550186348909048493835969600085658641777496497759016320678865718700471002447424955845303254067492681537299794879032911469560216374499 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G031082P07AtanSeries.lo) = N3.frac (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (16048735147772451652426642445483497931830278395277517332740329818395039297581702915210298072479131278303481750143701185854765482338051778380963395444053831627549 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G031082P07AtanSeries.hi) = N3.frac (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G031082P07AtanShifted.lo = N3.frac (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2649377c3db29aa6
  have hBridge21 : q11EdgeS003G031082P07AtanShifted.hi = N3.frac (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04e4fda0271fef97
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G031082P07AtanSeries.lo) = q11EdgeS003G031082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G031082P07AtanSeries.hi) = q11EdgeS003G031082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G031082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_11480c5bf87d7a52 : q11EdgeS003G031082P07AtanPositive.lo = N3.frac (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9bc7e8c823a72c8 : q11EdgeS003G031082P07AtanPositive.hi = N3.frac (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082P07AtanPositive_exact : atanP q11EdgeS003G031082P07AtanMagnitude = q11EdgeS003G031082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082P07AtanMagnitude q11EdgeS003G031082P07AtanReduced q11EdgeS003G031082P07AtanShifted q11EdgeS003G031082P07AtanPositive
    q11EdgeS003G031082P07AtanReduced_exact q11EdgeS003G031082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07AtanMagnitude = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70032835103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70032835103124999999 rfl
  have hInt7 : (1 : Int) * 70032835103125000000 < (192585829669553303387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 122552994566428303386 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082P07AtanShifted.lo = N3.frac (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2649377c3db29aa6
  have hBridge24 : q11EdgeS003G031082P07AtanShifted.hi = N3.frac (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_04e4fda0271fef97
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5142734098536185015912575971315345015899631697561037802234223069586618522397967131638293499417799300465495168507154009172723886925431727025163349961185365229393590813495035533 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P07AtanShifted.hi) = N3.frac (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5142734098522388504453958804173059201849663967712541451933761024898155502837261927528105478094136762630954086762769896603274928228362440797726078468805141814630388422407190899 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P07AtanShifted.lo) = N3.frac (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082P07AtanPositive.lo = N3.frac (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11480c5bf87d7a52
  have hBridge46 : q11EdgeS003G031082P07AtanPositive.hi = N3.frac (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9bc7e8c823a72c8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082P07AtanShifted.hi) = q11EdgeS003G031082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082P07AtanShifted.lo) = q11EdgeS003G031082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082P07AtanValue_exact : atanI q11EdgeS003G031082P07AtanArgument = q11EdgeS003G031082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082P07AtanArgument q11EdgeS003G031082P07AtanMagnitude q11EdgeS003G031082P07AtanPositive q11EdgeS003G031082P07AtanValue
    q11EdgeS003G031082P07AtanMagnitude_exact q11EdgeS003G031082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07AtanArgument = N3.frac (192585829669553303387) (70032835103125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (70032835103125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70032835103124999999 rfl
  have hInt7 : (0 : Int) * 70032835103125000000 ≤ (192585829669553303387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192585829669553303387 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082P07AtanPositive.lo = N3.frac (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_11480c5bf87d7a52
  have hBridge10 : q11EdgeS003G031082P07AtanPositive.hi = N3.frac (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9bc7e8c823a72c8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1343622861830 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9532834786035805929964604931505639246338966025637695168554208051722831180457229869266948281270709944367705811561484594937194677794420931946992432643812163272957197164899991552 rfl
  have hInt13 : (18018638879924311914060392656550053441029801116370888755653559257085998631786734520970312448282088051021181657490699085237505328534300368381940422017429578914091328918650976627 : Int) * 1099511627776 < ((1343622861830 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5212153207232365123509808057854281134820898070763290175673277915866203505447626663204741849611325331518463257091109744923824454316519821061725919882532028727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G031082P07AtanPositive.lo) = N3.frac (1343622861830) 1099511627776 := root129_rdn_cert (1343622861830 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1343622861832 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9957271645323461133202041975139271342656767047207041942207885424114317819539619856330921718364600697413095364864211647233798014597459248245190599390861248413317128443444330495 rfl
  have hInt17 : (18018638879938108425592734763658680110347140911166184707859820622256466578068577154918445643035274871518081189889493374186385132574632626308682789170364506093898123072370542221 : Int) * 1099511627776 ≤ (1343622861832 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4787716347944709920272371014220649038503097049193943402019600543474716866365236676140768412517434578473073703788382692627221117513481504763527753135482943586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G031082P07AtanPositive.hi) = N3.frac (1343622861832) 1099511627776 := root129_rup_cert (1343622861832 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082P07AtanValue.lo = N3.frac (671811430915) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G031082P07AtanValue.hi = N3.frac (167952857729) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1343622861830 : Int) * 549755813888 = (671811430915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082P07AtanPositive.lo) = q11EdgeS003G031082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1343622861832 : Int) * 137438953472 = (167952857729 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082P07AtanPositive.hi) = q11EdgeS003G031082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082P07 : EV := ⟨⟨((-420313945291 : Rat) / 1099511627776), ((-420313945287 : Rat) / 1099511627776)⟩, ⟨((513669445969 : Rat) / 2199023255552), ((256834722987 : Rat) / 1099511627776)⟩, ⟨((671811430915 : Rat) / 549755813888), ((167952857729 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G031082P07AtU_exact : edge q11EdgeS003G031082P07U q11EdgeS003G031082Y = q11EdgeS003G031082P07 := by
  refine q11Edge082_exact q11EdgeS003G031082P07U q11EdgeS003G031082Y q11EdgeS003G031082P07LogArgument q11EdgeS003G031082P07AtanArgument q11EdgeS003G031082P07LogValue q11EdgeS003G031082P07AtanValue q11EdgeS003G031082P07
    q11EdgeS003G031082P07LogArgument_exact q11EdgeS003G031082P07AtanArgument_exact q11EdgeS003G031082P07LogValue_exact q11EdgeS003G031082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082P07U = N3.frac (192585829669553303387) (162235665252859705625) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (162235665252859705625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162235665252859705624 rfl
  have hInt18 : (0 : Int) * 162235665252859705625 ≤ (192585829669553303387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 192585829669553303387 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082P07LogValue.lo = N3.frac (513669445969) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082P07LogValue.hi = N3.frac (256834722987) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (513669445969 : Int) * (2199023255552 : Int) = (513669445969 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) = N3.frac (513669445969) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (256834722987 : Int) * (1099511627776 : Int) = (256834722987 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) = N3.frac (256834722987) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082P07AtanValue.lo = N3.frac (671811430915) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G031082P07AtanValue.hi = N3.frac (167952857729) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((513669445969 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1685353809583 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1685353809583) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (192585829669553303387 : Int) * (-1685353809583 : Int) * (356760000770988035141407866880000 : Int) = (-324575261705284409889162626957621 : Int) * 162235665252859705625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) - (1 : Rat))) = N3.frac (-324575261705284409889162626957621) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (671811430915 : Int) * (2229750004818675219633799168 : Int) = (1176221479041616195952734375 : Int) * 259577064404575529 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.lo) = N3.frac (1176221479041616195952734375) (2229750004818675219633799168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (356760000770988035141407866880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-324575261705284409889162626957621 : Int) * 2229750004818675219633799168 + (1176221479041616195952734375 : Int) * 356760000770988035141407866880000) * (356760000770988035141407866880000 : Int) = (-136379825058625818536725126957621 : Int) * 356760000770988035141407866880000 * 2229750004818675219633799168 := rfl
  have hBridge57 : ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.lo)) = N3.frac (-136379825058625818536725126957621) (356760000770988035141407866880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((256834722987 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-842676904789 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) - (1 : Rat)) = N3.frac (-842676904789) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (162235665252859705625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (178380000385494017570703933440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (192585829669553303387 : Int) * (-842676904789 : Int) * (178380000385494017570703933440000 : Int) = (-162287630852160740370407430220343 : Int) * 162235665252859705625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) - (1 : Rat))) = N3.frac (-162287630852160740370407430220343) (178380000385494017570703933440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (557437501204668804908449792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (167952857729 : Int) * (557437501204668804908449792 : Int) = (294055369760841754207578125 : Int) * 259577064404575529 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.hi) = N3.frac (294055369760841754207578125) (557437501204668804908449792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (178380000385494017570703933440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (557437501204668804908449792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (178380000385494017570703933440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-162287630852160740370407430220343 : Int) * 557437501204668804908449792 + (294055369760841754207578125 : Int) * 178380000385494017570703933440000) * (178380000385494017570703933440000 : Int) = (-68189912528691379023982430220343 : Int) * 178380000385494017570703933440000 * 557437501204668804908449792 := rfl
  have hBridge77 : ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.hi)) = N3.frac (-68189912528691379023982430220343) (178380000385494017570703933440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (356760000770988035141407866880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-420313945291 : Int) * 356760000770988035141407866880000 ≤ (-136379825058625818536725126957621 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58394453426252831063206583599104 rfl
  have hInt80 : (-136379825058625818536725126957621 : Int) * 1099511627776 < ((-420313945291 : Int)+1) * 356760000770988035141407866880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298365547344735204078201283280895 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.lo))) = N3.frac (-420313945291) 1099511627776 := root129_rdn_cert (-420313945291 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (178380000385494017570703933440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-420313945287 : Int)-1) * 178380000385494017570703933440000 < (-68189912528691379023982430220343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177436956267059757952887351672831 rfl
  have hInt84 : (-68189912528691379023982430220343 : Int) * 1099511627776 ≤ (-420313945287 : Int) * 178380000385494017570703933440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 943044118434259617816581767168 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.hi))) = N3.frac (-420313945287) 1099511627776 := root129_rup_cert (-420313945287 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082P07.g.lo = N3.frac (-420313945291) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-420313945291 : Int) * 1099511627776 = (-420313945291 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.lo))) = q11EdgeS003G031082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082P07.g.hi = N3.frac (-420313945287) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-420313945287 : Int) * 1099511627776 = (-420313945287 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082P07AtanValue.hi))) = q11EdgeS003G031082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082P07.l.lo = N3.frac (513669445969) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (513669445969 : Int) * 2199023255552 = (513669445969 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.lo) = q11EdgeS003G031082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082P07.l.hi = N3.frac (256834722987) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (256834722987 : Int) * 1099511627776 = (256834722987 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082P07LogValue.hi) = q11EdgeS003G031082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082P07.a.lo = N3.frac (671811430915) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (671811430915 : Int) * 549755813888 = (671811430915 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G031082P07AtanValue.lo = q11EdgeS003G031082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082P07.a.hi = N3.frac (167952857729) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (167952857729 : Int) * 137438953472 = (167952857729 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G031082P07AtanValue.hi = q11EdgeS003G031082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082P07_exact : edge (q11EdgeS003G031082X - pinnedEdge 7) q11EdgeS003G031082Y = q11EdgeS003G031082P07 := by
  rw [q11EdgeS003G031082P07U_exact]
  exact q11EdgeS003G031082P07AtU_exact

end Li2Lean.P0.Q11Data
end
